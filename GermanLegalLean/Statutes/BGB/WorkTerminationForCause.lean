import GermanLegalLean.Statutes.BGB.WorkTermination
import GermanLegalLean.Statutes.BGB.ContractAdaptationAndTermination

namespace GermanLegalLean.BGB.WorkTerminationForCause

open AvoidanceGrounds (Moment Observation)
open ContractAdaptationAndTermination (Contract ImportantGround KnowledgePeriod Preparations)
open Obligations (Datum)
open PerformanceBreach (Occurrence Record)
open WorkAcceptance (Key)
open WorkContracts (Review caseFor fact gap)
open WorkTermination (Notice branchAt)

abbrev causeSource := "bgb.648a.1.1.either-party-may-terminate-without-notice-period"
abbrev balanceSource := "bgb.648a.1.2.unreasonable-continuation-to-completion"
abbrev portionSource := "bgb.648a.2.1.separable-part-termination"
abbrev procedureSource := "bgb.648a.3.1.corresponding-section-314-two-and-three"
abbrev assistanceSource := "bgb.648a.4.1.joint-performance-status"
abbrev refusalSource := "bgb.648a.4.2.burden-on-party-refusing-assistance"
abbrev absenceSource := "bgb.648a.4.2.burden-for-missing-qualified-meeting"
abbrev excuseSource := "bgb.648a.4.3.excused-and-promptly-reported-absence"
abbrev earnedSource := "bgb.648a.5.1.remuneration-only-for-rendered-work"
abbrev damagesSource := "bgb.648a.6.1.damages-are-preserved"

structure WorkGround where
  key : Key
  notice : String
  id : String
  event : Occurrence
  isContractualBreach : Evidence := .unknown
  allCircumstancesConsidered : Evidence := .unknown
  interestsOfBothPartiesBalanced : Evidence := .unknown
  continuedPerformanceUntilCompletionUnreasonable : Evidence := .unknown
  preparations : Preparations := {}
  knowledge : Record KnowledgePeriod := {}
  deriving Repr

def WorkGround.section314 (g : WorkGround) : ImportantGround := {
  id := g.id
  event := g.event
  isContractualBreach := g.isContractualBreach
  preparation := g.preparations
  knowledge := g.knowledge }

structure ImportantTermination where
  notice : Notice
  ground : WorkGround
  relevantPartIsSeparable : Evidence := .unknown
  deriving Repr

def ImportantTermination.scope (e : ImportantTermination) (r : Review) : Guard := .all [
  (e.notice.receipt r causeSource).1,
  fact causeSource "Der Werkvertrag bestand bei Zugang im geprüften Umfang" e.notice.extentAliveOnReceipt,
  match e.notice.key.part with
  | .whole => .top
  | .identified _ => fact portionSource "Der von der Teilkündigung erfasste Teil des geschuldeten Werks ist abgrenzbar"
      e.relevantPartIsSeparable]

def ImportantTermination.boundGround (e : ImportantTermination) : Guard := .all [
  .check "Kündigungsgrund ist genau dieser Erklärung und diesem Leistungsumfang zugeordnet"
    (e.ground.key == e.notice.key && e.ground.notice == e.notice.id && !e.ground.id.isEmpty),
  match e.notice.content with
  | .forCause id => .check "Erklärung knüpft rechtlich an den geprüften wichtigen Grund an" (id == e.ground.id)
  | .unknown => gap balanceSource "Erklärung ist dem bezeichneten wichtigen Grund zugeordnet"
  | .disputed => fact balanceSource "Auslegung der Kündigungserklärung ist streitig" .disputed
  | _ => .bottom]

def ImportantTermination.balancedGround (e : ImportantTermination) (r : Review) : Guard :=
  let g := e.ground
  .all [(e.notice.receipt r balanceSource).1,e.boundGround,
    (match (e.notice.receipt r balanceSource).2 with
    | some received => g.event.observed received "Der diesem Werkvertrag zugeordnete Umstand lag bis zum Zugang vor" [balanceSource]
    | none => gap balanceSource "Der Grund ist dem Werkvertrag beim Kündigungszugang zeitlich zugeordnet"),
    fact balanceSource "Alle Umstände des konkreten Werkvertragsfalls sind berücksichtigt" g.allCircumstancesConsidered,
    fact balanceSource "Die beiderseitigen Interessen sind für den bezeichneten Leistungsumfang abgewogen"
      g.interestsOfBothPartiesBalanced,
    fact balanceSource "Dem kündigenden Teil ist die Fortsetzung bis zur Fertigstellung dieses Werks unzumutbar"
      g.continuedPerformanceUntilCompletionUnreasonable]

def ImportantTermination.section314AtReceipt (e : ImportantTermination) (r : Review) (time : Tick) : Option Contract := do
  let formed ← r.concluded.when?.bind Moment.tick?
  if formed ≤ time then
    some ⟨r.ref.id,e.notice.sender,e.notice.recipient,⟨"Werkvertrag",formed,.yes⟩,.other,
      r.contractBetweenTheseParties,e.notice.extentAliveOnReceipt⟩
  else none

def ImportantTermination.procedureAndPeriod (e : ImportantTermination) (r : Review) : Guard := .all [
  (e.notice.receipt r procedureSource).1,e.boundGround,
  match (e.notice.receipt r procedureSource).2 with
  | some received =>
    match e.section314AtReceipt r received with
    | some context => e.ground.section314.exerciseRequirements context received
    | none => gap procedureSource "Zeitlich zugeordneter Vertrag für die entsprechende Prüfung nach § 314"
  | none => gap procedureSource "Zugang für die entsprechende Prüfung nach § 314 ist bestimmt"]

def ImportantTermination.operative (e : ImportantTermination) (r : Review) : Guard := .all [
  e.scope r,e.balancedGround r,e.procedureAndPeriod r,(e.notice.effect r causeSource).1]

def ImportantTermination.partial (e : ImportantTermination) (r : Review) : Guard := .all [
  e.operative r,
  match e.notice.key.part with | .identified _ => .top | .whole => .bottom]

structure StatusLink where
  key : Key
  termination : String
  effectiveAt : Tick
  deriving Repr

def StatusLink.sameEnding (l : StatusLink) (e : ImportantTermination) (r : Review) (source : String) : Guard := .all [
  e.operative r,
  .check "Befund ist der konkreten Kündigung und ihrem Wirkungszeitpunkt zugeordnet"
    (l.key == e.notice.key && l.termination == e.notice.id &&
      (e.notice.effect r source).2 == some l.effectiveAt)]

private def counterparts (e : ImportantTermination) (one other : String) : Bool :=
  let work := e.notice.key.contract
  (one == work.customer && other == work.contractor) || (one == work.contractor && other == work.customer)

private def observedAfter (event : Observation) (r : Review) (earlier : Tick) (source label : String) : Guard := .all [
  event.seen r.asOf label [source],
  match event.when?.bind Moment.tick? with
  | some time =>
    if time == earlier then gap source "Reihenfolge der Ereignisse bei gleicher Zeitmarke ist bestimmt"
    else .check "Das benannte Ereignis liegt nach seinem Bezugspunkt" (earlier < time)
  | none => gap source "Das Ereignis ist zum Bezugspunkt zeitlich bestimmt"]

structure StatusRequest where
  link : StatusLink
  id : String
  requester : String
  askedParty : String
  received : Observation := .unknown
  asksForJointDetermination : Evidence := .unknown
  deriving Repr

def StatusRequest.mayDemand (q : StatusRequest) (e : ImportantTermination) (r : Review) : Guard := .all [
  q.link.sameEnding e r assistanceSource,
  .check "Jede Vertragspartei kann die andere Partei zur Mitwirkung auffordern"
    (!q.id.isEmpty && counterparts e q.requester q.askedParty)]

def StatusRequest.made (q : StatusRequest) (e : ImportantTermination) (r : Review) : Guard := .all [
  q.mayDemand e r,
  observedAfter q.received r q.link.effectiveAt assistanceSource "Aufforderung nach Kündigung wurde zugeordnet empfangen",
  fact assistanceSource "Mitwirkung an der gemeinsamen Leistungsstandfeststellung für dieses Werk ist tatsächlich verlangt"
    q.asksForJointDetermination]

structure Refusal where
  request : String
  actor : String
  informedParty : String
  declared : Observation
  actuallyRefusedCooperation : Evidence := .unknown
  deriving Repr

def Refusal.bears (f : Refusal) (q : StatusRequest) (e : ImportantTermination) (r : Review) : Guard := .all [
  q.made e r,
  .check "Die ersuchte Partei verweigert dem anderen Teil genau die bezeichnete Mitwirkung"
    (f.request == q.id && f.actor == q.askedParty && f.informedParty == q.requester),
  (match q.received.when?.bind Moment.tick? with
  | some received => observedAfter f.declared r received refusalSource "Die Verweigerung ist nach der Aufforderung erfolgt"
  | none => gap refusalSource "Aufforderung und konkrete Verweigerung sind zeitlich zugeordnet"),
  fact refusalSource "Ersuchte Vertragspartei hat gerade diese gemeinsame Leistungsstandfeststellung verweigert"
    f.actuallyRefusedCooperation]

inductive AppointmentBasis where
  | agreed (partiesActuallyAgreed : Evidence)
  | setByOther (byParty : String) (notice : Observation)
      (noticeLegalAndAddressedToAbsentParty termWithinReasonablePeriod : Evidence)
  | unknown | disputed
  deriving Repr

structure Appointment where
  link : StatusLink
  id : String
  when : Observation
  properlyScheduledJointAssessment : Evidence := .unknown
  basis : AppointmentBasis := .unknown
  deriving Repr

def Appointment.qualifies (m : Appointment) (party other : String) (e : ImportantTermination) (r : Review) : Guard := .all [
  m.link.sameEnding e r absenceSource,
  .check "Bezeichneter Termin betrifft gerade diese Vertragsparteien"
    (!m.id.isEmpty && counterparts e party other),
  observedAfter m.when r m.link.effectiveAt absenceSource "Termin zur gemeinsamen Leistungsstandfeststellung fand nach der Kündigung statt",
  fact absenceSource "Der bezeichnete Termin betrifft die gemeinsame Feststellung des Leistungsstands im beendeten Umfang"
    m.properlyScheduledJointAssessment,
  match m.basis with
  | .agreed both => fact absenceSource "Termin war zwischen beiden Vertragsparteien vereinbart" both
  | .setByOther byParty received lawful adequate => .all [
      .check "Die andere Vertragspartei hat den Termin bestimmt" (byParty == other),
      observedAfter received r m.link.effectiveAt absenceSource "Terminmitteilung ist der abwesenden Partei nach der Kündigung zugegangen",
      (match received.when?.bind Moment.tick?,m.when.when?.bind Moment.tick? with
      | some got,some start =>
        if got == start then gap absenceSource "Zugang der Terminbestimmung liegt rechtlich vor Terminbeginn"
        else .check "Termin wurde vor seinem Beginn bestimmt und mitgeteilt" (got < start)
      | _,_ => gap absenceSource "Zeit von Mitteilung und Termin ist bestimmt"),
      fact absenceSource "Terminbestimmung und Zugang sind der abwesenden Partei im geprüften Fall rechtlich zugeordnet" lawful,
      fact absenceSource "Der andere Teil hat den Termin innerhalb einer rechtlich angemessenen Frist bestimmt" adequate]
  | .unknown => gap absenceSource "Vereinbarung oder Bestimmung eines qualifizierten Termins ist geprüft"
  | .disputed => fact absenceSource "Qualifizierung des Termins ist streitig" .disputed]

structure Excuse where
  appointment : String
  party : String
  informed : String
  cause : String
  becameKnown : Observation
  communicated : Observation
  actuallyPreventedAttendance : Evidence := .unknown
  partyResponsibleForCircumstance : Evidence := .unknown
  properNoticeOfSameCircumstance : Evidence := .unknown
  withoutUndueDelay : Evidence := .unknown
  deriving Repr

def Excuse.applies (x : Excuse) (m : Appointment) (party other : String) (r : Review) : Guard :=
  if x.appointment != m.id || x.party != party || x.informed != other || x.cause.isEmpty then
    gap excuseSource "Entschuldigungsbeleg betrifft genau den Termin, den verhinderten Teil und seinen Vertragspartner"
  else .all [
    fact excuseSource "Fernbleiben beruht auf genau dem bezeichneten Verhinderungsumstand" x.actuallyPreventedAttendance,
    .deny (fact excuseSource "Die ferngebliebene Partei hat den Umstand zu vertreten" x.partyResponsibleForCircumstance),
    x.becameKnown.seen r.asOf "Kenntnis vom Verhinderungsumstand" [excuseSource],
    x.communicated.seen r.asOf "Mitteilung des Verhinderungsumstands an die andere Partei" [excuseSource],
    (match x.becameKnown.when?,x.communicated.when? with
    | some known,some told => .check "Mitteilung liegt bei oder nach Kenntnis des mitgeteilten Umstands" (known.noLaterThan told)
    | _,_ => gap excuseSource "Mitteilung ist der Kenntnis zeitlich zugeordnet"),
    fact excuseSource "Der andere Teil wurde über gerade diesen Umstand ordnungsgemäß unterrichtet"
      x.properNoticeOfSameCircumstance,
    fact excuseSource "Mitteilung erfolgte ohne schuldhaftes Zögern" x.withoutUndueDelay]

inductive ExcuseHistory where
  | reviewed (excuse : Excuse) (noFurtherExcuse : Evidence)
  | noneAfterReview (closed : Evidence)
  | unknown | disputed
  deriving Repr

structure Nonattendance where
  appointment : Appointment
  absentParty : String
  otherParty : String
  remainedAbsent : Evidence := .unknown
  excuse : ExcuseHistory := .unknown
  deriving Repr

def Nonattendance.qualified (m : Nonattendance) (e : ImportantTermination) (r : Review) : Guard := .all [
  m.appointment.qualifies m.absentParty m.otherParty e r,
  fact absenceSource "Die bezeichnete Vertragspartei blieb dem Termin tatsächlich fern" m.remainedAbsent]

def Nonattendance.excuseSupported (m : Nonattendance) (r : Review) : Guard :=
  let label := "Ein weiterer entschuldigender und unverzüglich mitgeteilter Umstand kommt im geprüften Zeitraum hinzu"
  match m.excuse with
  | .reviewed entry complete => .any [entry.applies m.appointment m.absentParty m.otherParty r,
      fact excuseSource label (absentEvidence complete)]
  | .noneAfterReview complete => fact excuseSource label (absentEvidence complete)
  | .unknown => gap excuseSource "Fehlendes Vertretenmüssen und unverzügliche Mitteilung sind geprüft"
  | .disputed => fact excuseSource "Entschuldigung des Fernbleibens ist streitig" .disputed

def Nonattendance.excused (m : Nonattendance) (e : ImportantTermination) (r : Review) : Guard :=
  .all [m.qualified e r,m.excuseSupported r]

def Nonattendance.bears (m : Nonattendance) (e : ImportantTermination) (r : Review) : Guard :=
  .all [m.qualified e r,.deny (m.excuseSupported r)]

structure EarnedFee where
  link : StatusLink
  claim : String
  amountForRenderedWork : Datum Nat := .unknown
  contractValueOfWorkUntilEffect : Evidence := .unknown
  deriving Repr

def EarnedFee.owedOnlyForWorkToDate (p : EarnedFee) (e : ImportantTermination) (r : Review) : Guard := .all [
  p.link.sameEnding e r earnedSource,
  .check "Der Vergütungsanspruch für die zugeordnete Werkleistung ist bezeichnet" !p.claim.isEmpty]

def EarnedFee.amount (p : EarnedFee) (e : ImportantTermination) (r : Review) : Option Nat := do
  if !(.all [p.owedOnlyForWorkToDate e r,fact earnedSource
      "Bezifferte Vergütung entfällt genau auf den bis zum Wirksamwerden erbrachten Teil des bezeichneten Werks"
      p.contractValueOfWorkUntilEffect] : Guard).established then none
  else p.amountForRenderedWork.value?

structure DamageClaim where
  link : StatusLink
  id : String
  otherLegalBasis : String
  independentConditions : Evidence := .unknown
  deriving Repr

def DamageClaim.preserved (d : DamageClaim) (e : ImportantTermination) (r : Review) : Guard := .all [
  d.link.sameEnding e r damagesSource,
  .check "Der konkrete Schadensersatzanspruch und seine eigenständige Anspruchsgrundlage sind bezeichnet"
    (!d.id.isEmpty && !d.otherLegalBasis.isEmpty),
  fact damagesSource "Berechtigung zum Schadensersatz ist aus der eigenständigen Grundlage festgestellt"
    d.independentConditions]


namespace Examples

open Std.Time
open WorkTermination.Examples (atDay contract evidence key tick work openIssue)
open ContractAdaptationAndTermination (AddressedStep RemedyPeriod Warning PerformanceRefusal EssentialTerm)

def causeId := "Pflichtverletzung P64"
def endingId := "Kündigung aus wichtigem Grund K12"
def entry (description : String) (d : Day.Ordinal) : Occurrence := ⟨description,tick d,.yes⟩
def recorded (fact : α) : Record α := ⟨some fact,.yes⟩
def absent : Record α := ⟨none,.yes⟩
def instruction : AddressedStep :=
  ⟨"Abhilfe A31",work.id,causeId,work.contractor,work.customer,entry "Abgabe" 6,entry "Zugang" 7,.yes⟩
def reasonablePeriod : RemedyPeriod := ⟨instruction,⟨some (tick 10),.yes⟩,.yes,.yes⟩
def noPreparation : Preparations := {
  period := absent
  warning := absent
  refusedSeriouslyAndFinally := absent
  essential := {fixedInContract := .no}
  specialCircumstances := absent
  balancedImmediateTermination := .no }
def knowledge : KnowledgePeriod := ⟨entry "Kenntnis des Kündigungsgrundes" 5,work.contractor,causeId,⟨some (tick 12),.yes⟩,.unknown⟩
def legalGround : WorkGround := {
  key, notice := endingId, id := causeId, event := entry "Festgestellte Pflichtverletzung" 4
  isContractualBreach := .yes
  allCircumstancesConsidered := .yes
  interestsOfBothPartiesBalanced := .yes
  continuedPerformanceUntilCompletionUnreasonable := .yes
  preparations := {noPreparation with period := recorded reasonablePeriod}
  knowledge := recorded knowledge }
def notice : Notice :=
  ⟨key,endingId,work.contractor,work.customer,.occurred (atDay 11),evidence endingId work.customer 11 12,
    .forCause causeId,.later (tick 14) .yes,.yes,.yes,.yes,.yes⟩
def ending : ImportantTermination := ⟨notice,legalGround,.unknown⟩
def customerEnding : ImportantTermination := {ending with
  notice.sender := work.customer
  notice.recipient := work.contractor
  notice.access := evidence endingId work.contractor 11 12
  ground.isContractualBreach := .no
  ground.preparations := noPreparation
  ground.knowledge := recorded {knowledge with byParty := work.customer}}
def earlyEnd : ImportantTermination := {ending with
  ground.preparations.period := recorded {reasonablePeriod with expiry := ⟨some (tick 16),.yes⟩}}
def lateEnd : ImportantTermination := {ending with ground.knowledge := recorded {knowledge with cutoff := ⟨some (tick 11),.yes⟩}}
def warned : ImportantTermination :=
  let warning : Warning := ⟨instruction,.yes,recorded (entry "Ohne Abhilfe geblieben" 9)⟩
  {ending with ground.preparations := {noPreparation with warning := recorded warning}}
def refusedPerformance : ImportantTermination :=
  let refusal : PerformanceRefusal := ⟨entry "Endgültige Weigerung" 8,work.id,causeId,work.customer,.yes,.yes⟩
  {ending with ground.preparations := {noPreparation with refusedSeriouslyAndFinally := recorded refusal}}
def missedTerm : ImportantTermination :=
  let essential : EssentialTerm := ⟨⟨some (tick 8),.yes⟩,.yes,.yes,.yes,absent,.yes⟩
  {ending with ground.preparations := {noPreparation with essential := essential}}
def immediate : ImportantTermination :=
  {ending with ground.preparations := {noPreparation with
    specialCircumstances := recorded (entry "Konkrete, rechtsgeprüfte Gefährdung" 9)
    balancedImmediateTermination := .yes}}
def partialKey : Key := {key with part := .identified "Eigenständige Motorsteuerung"}
def partialEnd : ImportantTermination := {ending with
  notice.key := partialKey
  ground.key := partialKey
  relevantPartIsSeparable := .yes}
def linked : StatusLink := ⟨key,endingId,tick 14⟩
def request : StatusRequest := ⟨linked,"Feststellungsverlangen F13",work.customer,work.contractor,.occurred (atDay 15),.yes⟩
def refusal : Refusal := ⟨request.id,work.contractor,work.customer,.occurred (atDay 17),.yes⟩
def meeting : Appointment := ⟨linked,"Leistungsstandtermin S31",.occurred (atDay 21),.yes,
  .setByOther work.customer (.occurred (atDay 17)) .yes .yes⟩
def mutuallyAgreed : Appointment := {meeting with basis := .agreed .yes}
def noAttendance : Nonattendance := ⟨meeting,work.contractor,work.customer,.yes,.noneAfterReview .yes⟩
def excuse : Excuse := ⟨meeting.id,work.contractor,work.customer,"Nicht zu vertretender medizinischer Notfall",
  .occurred (atDay 21),.occurred (atDay 21),.yes,.no,.yes,.yes⟩
def excused : Nonattendance := {noAttendance with excuse := .reviewed excuse .yes}
def charged : EarnedFee := ⟨linked,"Vergütung für festgestellten Leistungsstand",.found 38700,.yes⟩
def damage : DamageClaim := ⟨linked,"Konkret zugeordneter Folgeschaden","§ 280 Abs. 1 BGB",.yes⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

theorem either_party_needs_the_important_ground_separately_from_procedure_and_time :
    (ending.operative contract).established ∧ (customerEnding.operative contract).established ∧
    ({customerEnding with ground.event := entry "Vorbestehender und erst später bekannter Umstand" 1}.operative
      contract).established ∧
    (ending.notice.effect contract causeSource).2 = some (tick 14) ∧
    ({ending with ground.continuedPerformanceUntilCompletionUnreasonable := .no}.operative contract).established false ∧
    openIssue ({ending with ground.interestsOfBothPartiesBalanced := .unknown}.operative contract) ∧
    (earlyEnd.operative contract).established false ∧ (lateEnd.operative contract).established false ∧
    (warned.operative contract).established ∧ (refusedPerformance.operative contract).established ∧
    (missedTerm.operative contract).established ∧ (immediate.operative contract).established := by decide

theorem part_termination_is_for_the_identified_separable_part :
    (partialEnd.partial contract).established ∧
    ({partialEnd with relevantPartIsSeparable := .no}.operative contract).established false ∧
    openIssue ({partialEnd with relevantPartIsSeparable := .unknown}.operative contract) ∧
    ({partialEnd with ground.key := key}.operative contract).established false ∧
    (ending.partial contract).established false := by decide

theorem status_proof_burden_distinguishes_refusal_nonattendance_and_excused_absence :
    (request.mayDemand ending contract).established ∧
    ({request with received := .occurred (atDay 13)}.made ending contract).established false ∧
    (refusal.bears request ending contract).established ∧
    (noAttendance.bears ending contract).established ∧
    ({noAttendance with appointment := mutuallyAgreed}.bears ending contract).established ∧
    ({noAttendance with appointment.basis := .setByOther work.customer (.occurred (atDay 20)) .yes .no}.bears
      ending contract).established false ∧
    (excused.excused ending contract).established ∧ (excused.bears ending contract).established false ∧
    ({excused with excuse := .reviewed {excuse with withoutUndueDelay := .no} .yes}.bears ending contract).established ∧
    openIssue ({noAttendance with excuse := .unknown}.bears ending contract) := by decide

theorem only_rendered_work_is_valued_at_effect_and_damages_remain_independent :
    charged.amount ending contract = some 38700 ∧
    ({charged with link.effectiveAt := tick 12}.amount ending contract) = none ∧
    (charged.owedOnlyForWorkToDate ending contract).established ∧
    (damage.preserved ending contract).established ∧
    openIssue ({damage with independentConditions := .unknown}.preserved ending contract) := by decide

private def exitCase (id description : String) (e : ImportantTermination) : PackageCase :=
  let stamp := (e.notice.effect contract causeSource).2
  caseFor id description contract [
    branchAt contract "important-termination-operative" [causeSource]
      "Die bezeichnete Kündigung aus wichtigem Grund beendet das Werkverhältnis im geprüften Umfang ohne Kündigungsfrist."
      (e.operative contract) stamp,
    branchAt contract "continuation-unreasonable-to-completion" [balanceSource]
      "Fortsetzung bis Fertigstellung ist in der belegten Interessenabwägung unzumutbar."
      (e.balancedGround contract) none,
    branchAt contract "separable-part-is-ended" [portionSource]
      "Die Teilkündigung erfasst den bezeichneten abgrenzbaren Teil." (e.partial contract) stamp,
    branchAt contract "corresponding-preparation-and-deadline" [procedureSource]
      "Die entsprechend geltenden Anforderungen zu Abhilfe oder Ausnahme und zur angemessenen Frist für die Kündigung seit Kenntnis sind erfüllt."
      (e.procedureAndPeriod contract) (e.notice.receipt contract procedureSource).2]

private def statusCase (id description : String) (m : Nonattendance) : PackageCase :=
  caseFor id description contract [
    branchAt contract "joint-status-assistance" [assistanceSource]
      "Die bezeichnete Vertragspartei kann Mitwirkung an der gemeinsamen Leistungsstandfeststellung verlangen."
      (request.made ending contract) (request.received.when?.bind Moment.tick?),
    branchAt contract "burden-by-nonattendance" [absenceSource]
      s!"Die ferngebliebene Partei trägt die Beweislast für den Leistungsstand zum Kündigungswirkungstermin t={m.appointment.link.effectiveAt}."
      (m.bears ending contract) (m.appointment.when.when?.bind Moment.tick?),
    branchAt contract "excuse-bars-shift-by-nonattendance" [excuseSource]
      "Das entschuldigte und unverzüglich mitgeteilte Fernbleiben verlagert die Beweislast aus diesem Grund nicht."
      (m.excused ending contract) (m.appointment.when.when?.bind Moment.tick?)]

private def consequenceCase (id description : String) (p : EarnedFee) (d : DamageClaim) : PackageCase :=
  caseFor id description contract [
    branchAt contract "work-fee-only-for-work-rendered" [earnedSource]
      ((p.amount ending contract).elim "Vergütung nur für erbrachte Leistung, Betrag offen."
        (fun n => s!"Vergütung für bis zur Kündigung erbrachte Leistung {n} Cent."))
      (p.owedOnlyForWorkToDate ending contract) (some p.link.effectiveAt),
    branchAt contract "termination-does-not-exclude-damages" [damagesSource]
      "Die wirksame Kündigung schließt unabhängig begründeten Schadensersatz nicht aus."
      (ending.operative contract) (ending.notice.effect contract damagesSource).2,
    branchAt contract "independently-established-damages-preserved" [damagesSource]
      "Der eigenständig festgestellte Schadensersatzanspruch bleibt von der Kündigung unberührt."
      (d.preserved ending contract) (some d.link.effectiveAt)]

def cases : List PackageCase := [
  exitCase "648a-UNTERNEHMER-ABHILFEFRIST" "Der Unternehmer kündigt nach erfolglosem Ablauf einer Abhilfefrist rechtzeitig." ending,
  exitCase "648a-BESTELLER-ANDERER-GRUND" "Der Besteller kündigt rechtzeitig wegen eines wichtigen Grundes außerhalb einer Vertragsverletzung."
    customerEnding,
  exitCase "648a-INTERESSENABWAEGUNG-OFFEN" "Die beiderseitigen Interessen sind noch nicht vollständig abgewogen."
    {ending with ground.interestsOfBothPartiesBalanced := .unknown},
  exitCase "648a-ABHILFEFRIST-LAEUFT" "Die Abhilfefrist war bei Zugang noch nicht abgelaufen. Andere Wege wurden ausgeschlossen." earlyEnd,
  exitCase "648a-KENNTNISFRIST-VERSTRICHEN" "Die angemessene und rechtlich bestimmte Frist seit Kenntnis ist bei Zugang abgelaufen." lateEnd,
  exitCase "648a-ERFOLGLOSE-ABMAHNUNG" "Eine zugeordnete Abmahnung ist erfolglos geblieben." warned,
  exitCase "648a-ENDGUELTIGE-VERWEIGERUNG" "Ernsthafte endgültige Leistungsverweigerung macht die Abhilfefrist entbehrlich." refusedPerformance,
  exitCase "648a-WESENTLICHER-TERMIN" "Der als wesentlich vereinbarte Leistungstermin wurde versäumt." missedTerm,
  exitCase "648a-BESONDERE-UMSTAENDE" "Besondere abgewogene Umstände rechtfertigen die sofortige Kündigung." immediate,
  exitCase "648a-TEIL-ABGRENZBAR" "Die Kündigung betrifft die rechtlich abgrenzbare Motorsteuerung." partialEnd,
  exitCase "648a-TEIL-NICHT-ABGRENZBAR" "Der im Dokument genannte Werkteil ist rechtlich nicht abgrenzbar."
    {partialEnd with relevantPartIsSeparable := .no},
  caseFor "648a-MITWIRKUNG-VERWEIGERT" "Die ersuchte Partei verweigert nach Zugang des Verlangens ihre Mitwirkung." contract [
    branchAt contract "joint-status-assistance" [assistanceSource]
      "Mitwirkung an der gemeinsamen Leistungsstandfeststellung wurde nach der Kündigung verlangt." (request.made ending contract)
      (request.received.when?.bind Moment.tick?),
    branchAt contract "burden-by-refusal" [refusalSource]
      s!"Die verweigernde Partei trägt die Beweislast für den Leistungsstand zum Kündigungswirkungstermin t={request.link.effectiveAt}."
      (refusal.bears request ending contract) (refusal.declared.when?.bind Moment.tick?)],
  statusCase "648a-QUALIFIZIERTER-TERMIN-FERNGEBLIEBEN" "Die ersuchte Partei fehlt beim rechtzeitig von der anderen Seite bestimmten Termin."
    noAttendance,
  statusCase "648a-VEREINBARTER-TERMIN-FERNGEBLIEBEN" "Die Partei fehlt bei einem vereinbarten Termin."
    {noAttendance with appointment := mutuallyAgreed},
  statusCase "648a-TERMINFRIST-UNANGEMESSEN" "Die andere Partei hat den Termin mit unangemessen kurzer Frist bestimmt."
    {noAttendance with appointment.basis := .setByOther work.customer (.occurred (atDay 20)) .yes .no},
  statusCase "648a-FERNBLEIBEN-ENTSCHULDIGT" "Der nicht zu vertretende Hinderungsgrund ist unverzüglich mitgeteilt." excused,
  statusCase "648a-MITTEILUNG-ZU-SPAET" "Die Mitteilung über den Hinderungsgrund ist als verspätet beurteilt."
    {excused with excuse := .reviewed {excuse with withoutUndueDelay := .no} .yes},
  statusCase "648a-ENTSCHULDIGUNG-OFFEN" "Ob ein nicht zu vertretender Grund unverzüglich mitgeteilt wurde, bleibt offen."
    {noAttendance with excuse := .unknown},
  consequenceCase "648a-VERGUETUNG-UND-SCHADEN" "Auf den Leistungsstand am Wirkungstag entfallen 38.700 Cent. Ein anderer Anspruch ist belegt."
    charged damage,
  consequenceCase "648a-FALSCHER-LEISTUNGSSTAND" "Die Vergütung wurde auf den früheren Zugangstag bemessen. Eigenständiger Schadensersatz bleibt offen."
    {charged with link.effectiveAt := tick 12} {damage with independentConditions := .unknown}
]

end Examples

def package : Package :=
  ⟨"work-termination-for-cause","Kündigung aus wichtigem Grund und Leistungsstand nach § 648a BGB",Examples.cases⟩

end GermanLegalLean.BGB.WorkTerminationForCause
