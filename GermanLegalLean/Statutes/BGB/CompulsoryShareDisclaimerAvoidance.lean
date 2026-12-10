import GermanLegalLean.Statutes.BGB.CompulsoryShareElections
import GermanLegalLean.Statutes.BGB.InheritanceAvoidance

namespace GermanLegalLean.BGB.CompulsoryShareDisclaimerAvoidance

open CompulsoryShareBasics (ClaimKey EligibleClaimant fact gap emit)
open CompulsoryShareElections (BurdenKind HeirElection Legatee ElectionFile)
open InheritanceAcceptance (Observed ActionEvent)
open InheritanceAvoidance.Avoidance (RelativeClock AbsoluteClock)
open PerformanceBreach (Occurrence)

abbrev groundSource := "bgb.2308.1.1.disclaimer-can-be-avoided-if-a-covered-burden-ended-without-known-removal"
abbrev correspondingSource := "bgb.2308.2.1.challenge-of-legacy-disclaimer-follows-inheritance-disclaimer-rules-correspondingly"
abbrev recipientSource := "bgb.2308.2.2.legacy-disclaimer-challenge-is-addressed-to-the-burdened-person"

structure LegacyDisclaimer where
  legatee : Legatee
  file : ElectionFile
  event : String
  deemedAtDeadline : Bool
  time : Tick

def LegacyDisclaimer.bound (l : LegacyDisclaimer) : Guard :=
  let m := l.legatee
  let linked := if l.deemedAtDeadline then
      match l.file.request with
      | some r => .all [l.file.fictiveDisclaimer m,
          .check "Angefochten wird die konkrete gesetzlich fingierte Ausschlagung bei Ablauf dieser Annahmefrist"
            (r.request.issued.name == l.event && r.deadline.firstAfterEnd == l.time)]
      | none => gap correspondingSource "Die angefochtene fingierte Ausschlagung und ihr Fristbeleg sind zugeordnet"
    else match l.file.actualRenunciation with
      | some d => .all [l.file.actualDisclaimer m,
          .check "Angefochten wird diese tatsächliche Ausschlagung unter ihrem konkreten Zugang"
            (d.declaration.id == l.event && d.declaration.received.time == some l.time)]
      | none => gap correspondingSource "Die angefochtene tatsächlich zugegangene Ausschlagung ist zugeordnet"
  .all [m.bound,l.file.disclaimed m,linked]

inductive OriginalDisclaimer where
  | inheritance (review : HeirElection)
  | legacy (review : LegacyDisclaimer)

def OriginalDisclaimer.person : OriginalDisclaimer → EligibleClaimant
  | .inheritance h => h.claimant
  | .legacy l => l.legatee.claimant

def OriginalDisclaimer.act : OriginalDisclaimer → String
  | .inheritance h => h.disclaimerEvent
  | .legacy l => l.event

def OriginalDisclaimer.time : OriginalDisclaimer → Option Tick
  | .inheritance h => (h.hearing.events.find? (·.id == h.disclaimerEvent)).map (·.time)
  | .legacy l => some l.time

def OriginalDisclaimer.legalSubject : OriginalDisclaimer → String
  | .inheritance h => h.appointment.heirClause
  | .legacy l => l.legatee.grant.key.scope.clause

def OriginalDisclaimer.legalInstrument : OriginalDisclaimer → String
  | .inheritance h => h.appointment.instrument
  | .legacy l => l.legatee.grant.key.scope.will

def OriginalDisclaimer.extent : OriginalDisclaimer → String
  | .inheritance h => h.appointment.affectedExtent
  | .legacy l => l.legatee.grant.key.scope.extent

def OriginalDisclaimer.bound : OriginalDisclaimer → Guard
  | .inheritance h => h.disclaimed
  | .legacy l => l.bound

structure BurdenRemoval where
  claim : ClaimKey
  instrument : String
  subjectClause : String
  legalExtent : String
  burdenClause : String
  burdenKind : BurdenKind
  removal : Occurrence
  originallyLimitedTheExactSubject : Evidence := .unknown
  legallyRemovedByThisEventBeforeDisclaimer : Evidence := .unknown
  knewAboutThisRemovalAtDisclaimer : Evidence := .unknown
  deriving Repr

def BurdenRemoval.relatedToOriginal (b : BurdenRemoval) (d : OriginalDisclaimer) : Guard :=
  let exact := match d with
    | .inheritance h => .check "Typ und Kennung entsprechen der ursprünglich gewählten Beschwerung des Erbteils"
        (h.appointment.kind == b.burdenKind && h.appointment.burdenClause == b.burdenClause)
    | .legacy _ => .top
  .all [d.bound,exact,
    .check "Aufhebung der Beschränkung oder Beschwerung gehört zu genau derselben Verfügung, Person und demselben Ausschnitt"
      (b.claim == d.person.key && b.instrument == d.legalInstrument && b.subjectClause == d.legalSubject &&
        b.legalExtent == d.extent && !b.burdenClause.isEmpty && !b.removal.name.isEmpty),
    b.burdenKind.covered,
    fact groundSource "Die genau bezeichnete Zuwendung war ursprünglich in dieser gesetzlichen Art beschränkt oder beschwert"
      b.originallyLimitedTheExactSubject]

def BurdenRemoval.avoidsBecauseUnknown (b : BurdenRemoval) (d : OriginalDisclaimer) : Guard :=
  .all [b.relatedToOriginal d,
    b.removal.observed d.person.estate.asOf "Tatsächlich festgestellte Beseitigung der rechtlichen Belastung" [groundSource],
    match d.time with
    | none => gap groundSource "Ein eindeutig zugeordneter wirksamer Ausschlagungszeitpunkt ist festgestellt"
    | some t =>
      if b.removal.name == d.act && b.removal.established == .yes then
        fact groundSource "Beseitigung der Belastung und die davon verschiedene Ausschlagung teilen eine Ereigniskennung" .disputed
      else if b.removal.atTime == t then
        fact groundSource "Der Wegfall lag im konkret festgestellten Ablauf trotz gleicher Zeitmarke bereits bei Ausschlagung vor"
          b.legallyRemovedByThisEventBeforeDisclaimer
      else .all [.check "Die konkret zugeordnete Belastung entfiel vor der Ausschlagung" (b.removal.atTime < t),
        fact groundSource "Mit dem tatsächlichen Vorgang ist die konkrete Belastung rechtlich weggefallen"
          b.legallyRemovedByThisEventBeforeDisclaimer],
    .deny (fact groundSource "Der Pflichtteilsberechtigte kannte diesen Wegfall bei seiner konkreten Ausschlagung"
      b.knewAboutThisRemovalAtDisclaimer)]

structure Discovery where
  claim : ClaimKey
  originalAct : String
  reasonAct : String
  knowing : Occurrence
  legallySufficientKnowledgeOfThisGround : Evidence := .unknown
  deriving Repr

def Discovery.contradictsIgnorance (k : Discovery) (d : OriginalDisclaimer) (b : BurdenRemoval) : Bool :=
  k.claim == d.person.key && k.originalAct == d.act && k.reasonAct == b.removal.name &&
  !k.knowing.name.isEmpty && k.knowing.established == .yes && k.knowing.atTime ≤ d.person.estate.asOf &&
  k.legallySufficientKnowledgeOfThisGround == .yes && b.knewAboutThisRemovalAtDisclaimer == .no &&
  d.time.any (k.knowing.atTime < ·)

def Discovery.bound (k : Discovery) (d : OriginalDisclaimer) (b : BurdenRemoval) : Guard := .all [
  .check "Kenntnis vom Anfechtungsgrund betrifft genau diese Ausschlagung und den bezeichneten Wegfall"
    (k.claim == d.person.key && k.originalAct == d.act && k.reasonAct == b.removal.name && !k.knowing.name.isEmpty),
  k.knowing.observed d.person.estate.asOf "Maßgebliche Kenntnis vom konkreten Anfechtungsgrund" [correspondingSource],
  match d.time with
  | some t =>
    if k.knowing.name == d.act && k.knowing.established == .yes then
      fact correspondingSource "Die erst nach der Ausschlagung gewonnene Kenntnis teilt deren Ereigniskennung" .disputed
    else if k.knowing.name == b.removal.name && k.knowing.atTime != b.removal.atTime &&
        k.knowing.established == .yes && b.removal.established == .yes then
      fact correspondingSource "Wegfall und Kenntnis teilen dieselbe Kennung mit unterschiedlichen Zeitangaben" .disputed
    else if t == k.knowing.atTime then gap correspondingSource "Die Reihenfolge von Ausschlagung und nachfolgender Kenntnis bei gleicher Zeitmarke steht fest"
    else if k.contradictsIgnorance d b then
      fact correspondingSource "Vorherige positive Kenntnis widerspricht der für die Ausschlagung belegten Unkenntnis" .disputed
    else .check "Kenntnis von diesem Anfechtungsgrund entsteht in der Fallakte nach der Ausschlagung" (t < k.knowing.atTime)
  | none => gap correspondingSource "Der aufgeklärte Anfechtungsgrund ist zur ursprünglichen Ausschlagung datiert",
  fact correspondingSource "Nach dem konkret belegten Wissensstand war der rechtlich maßgebliche Anfechtungsgrund bekannt"
    k.legallySufficientKnowledgeOfThisGround]

structure Review where
  original : OriginalDisclaimer
  removal : BurdenRemoval
  discovery : Discovery
  suppliedRelative : RelativeClock := {}
  absolute : AbsoluteClock := {}

def Review.cause (r : Review) : Guard :=
  .all [r.removal.avoidsBecauseUnknown r.original,
    if r.discovery.contradictsIgnorance r.original r.removal then
      fact groundSource "Vor der Ausschlagung nachgewiesene Kenntnis des konkreten Wegfalls widerspricht der zugleich behaupteten Unkenntnis" .disputed
    else .top]

def Review.clock (r : Review) : RelativeClock :=
  let checked := r.discovery.bound r.original r.removal
  let heard : Observed := ⟨some r.discovery.knowing.atTime,
    if checked.established then .yes else if checked.gaps.any (·.evidence == .disputed) then .disputed else .unknown⟩
  {r.suppliedRelative with legalCause := .other,knowledgeOfCause := heard}

def Review.probate (r : Review) : InheritanceAcceptance.Context :=
  let p := r.original.person
  ⟨p.estate.id,p.estate.description,p.estate.decedent,p.estate.estate,p.beneficiary.id,p.estate.fallAt,p.estate.asOf,
    p.estate.applicableText,p.estate.deathEstablished⟩

def Review.timeLimits (r : Review) (effective : Tick) : Guard :=
  .all [.deny (r.clock.expiredBy r.probate effective),
    .deny (r.absolute.expiredBy r.original.time effective)]

def Review.afterDisclaimer (r : Review) (e : Occurrence) : Guard :=
  match r.original.time with
  | none => gap groundSource "Datierung der tatsächlichen oder fingierten Ausschlagung fehlt"
  | some stamp =>
    if e.name == r.original.act || e.name == r.removal.removal.name then
      fact groundSource "Anfechtung und ein ihr vorausliegender rechtlicher Vorgang teilen eine Ereigniskennung" .disputed
    else if e.atTime == stamp then gap groundSource "Reihenfolge der Anfechtung nach Ausschlagung bei gleicher Zeitmarke"
    else .check "Die Anfechtung der Ausschlagung wird als eigene spätere Erklärung abgegeben" (stamp < e.atTime)

def Review.heirAvoidance (r : Review) (notice : ActionEvent) (targetsOriginal authorized : Evidence) : Guard :=
  match r.original with
  | .inheritance e =>
    match e.fileForDisclaimer with
    | some original =>
      let proof : InheritanceAvoidance.Avoidance.Facts := {
        link := ⟨original.context,original,e.appointment.callingGround,.yes⟩
        target := .disclaimer e.disclaimerEvent
        declaration := notice
        targetsOriginalAct := targetsOriginal
        voidableGround := if r.cause.established then .yes else .unknown
        authorizedToAvoid := authorized
        relative := r.clock
        absolute := r.absolute }
      .all [r.cause,r.afterDisclaimer ⟨notice.id,notice.declaredAt,notice.happened⟩,proof.eligible]
    | none => .all [r.cause,gap groundSource "Ausgangsausschlagung und Fristakte sind für die Anfechtung verknüpft"]
  | .legacy _ => .bottom

structure LegacyNotice where
  challenge : ClaimKey
  target : String
  declarant : String
  addressee : String
  issued : Occurrence
  received : Occurrence
  preciseBearer : TestamentaryLegacyAllocation.Burden.Facts
  authorizedToChallenge : Evidence := .unknown
  legalReceiptOfThisDeclaration : Evidence := .unknown
  remainingFormalRequirementsUnderCorrespondingApplication : Evidence := .unknown

def LegacyNotice.toBearer (n : LegacyNotice) (r : Review) (l : LegacyDisclaimer) : Guard :=
  .all [
    .check "Erklärung, angegriffene Ausschlagung und der beim Zugang rechtlich beschwerte Adressat sind genau zugeordnet"
      (n.challenge == r.original.person.key && n.target == r.original.act && n.declarant == l.legatee.grant.original &&
        n.addressee == n.preciseBearer.holder && n.preciseBearer.legacy.scope.key == l.legatee.grant.key.scope &&
        n.preciseBearer.legacy.scope.asOf == n.received.atTime && !n.issued.name.isEmpty && !n.received.name.isEmpty),
    n.preciseBearer.burdened,
    n.issued.observed r.original.person.estate.asOf "Abgabe der Anfechtungserklärung" [recipientSource],
    n.received.observed r.original.person.estate.asOf "Zugang der Anfechtungserklärung beim Beschwerten" [recipientSource],
    if n.received.name == n.issued.name && n.received.atTime != n.issued.atTime &&
        n.received.established == .yes && n.issued.established == .yes then
      fact recipientSource "Abgabe und Zugang derselben Anfechtung teilen eine Kennung mit verschiedenen Zeiten" .disputed
    else if n.received.name == r.original.act || n.received.name == r.removal.removal.name then
      fact recipientSource "Zugang der Anfechtung teilt eine Kennung mit einem vorausliegenden rechtlich eigenständigen Ereignis" .disputed
    else .check "Der Zugang liegt bei oder nach der bezeichneten Abgabe" (n.issued.atTime ≤ n.received.atTime),
    fact recipientSource "Die Erklärung ist beim konkret Beschwerten in diesem Fall rechtlich zugegangen"
      n.legalReceiptOfThisDeclaration]

def Review.legacyAvoidance (r : Review) (n : LegacyNotice) : Guard :=
  match r.original with
  | .inheritance _ => .bottom
  | .legacy l => .all [r.cause,r.afterDisclaimer n.issued,n.toBearer r l,r.timeLimits n.received.atTime,
      fact correspondingSource "Die handelnde Person darf das konkrete Vermächtnisrecht anfechten" n.authorizedToChallenge,
      fact correspondingSource "Die über Empfänger und Zugang hinausgehenden anwendbaren Verfahrens- und Formanforderungen sind für diese Erklärung rechtlich geprüft"
        n.remainingFormalRequirementsUnderCorrespondingApplication]

def Review.legacyFindings (r : Review) (n : LegacyNotice) : List (Branch String) :=
  let subject := r.original.person.subject ++ " · " ++ r.original.legalSubject ++ " · " ++ r.original.act
  [emit "2308-disclaimer-avoidable-because-the-covered-burden-was-already-removed-and-unknown" subject
    "Die konkrete Ausschlagung ist wegen der bei ihrer Erklärung bereits beseitigten, dem Pflichtteilsberechtigten in ihrem Wegfall unbekannten Belastung anfechtbar."
    groundSource r.cause r.original.time,
   emit "2308-the-challenge-of-the-legacy-disclaimer-satisfies-the-corresponding-requirements" subject
    "Die Anfechtung der Ausschlagung des bezeichneten Vermächtnisses erfüllt die im Modell entsprechend geprüften Frist- und übrigen Voraussetzungen. Die Folge richtet sich entsprechend nach § 1957 Absatz 1."
    correspondingSource (r.legacyAvoidance n) (some n.received.atTime),
   emit "2308-the-burdened-person-received-the-exact-legacy-challenge" (subject ++ " · " ++ n.addressee)
    "Die Anfechtungserklärung zur konkret bezeichneten Ausschlagung ist dem Beschwerten rechtlich zugegangen."
    recipientSource (match r.original with | .legacy l => n.toBearer r l | _ => .bottom) (some n.received.atTime)]

def Review.inheritanceFindings (r : Review) (notice : ActionEvent) (targets authorized : Evidence) : List (Branch String) :=
  let subject := r.original.person.subject ++ " · " ++ r.original.legalSubject ++ " · " ++ r.original.act
  [emit "2308-heir-is-entitled-to-challenge-the-disclaimer-on-the-specific-removal-ground" subject
    "Der bereits eingetretene und unbekannte Wegfall der konkreten erbrechtlichen Belastung eröffnet den besonderen Anfechtungsgrund."
    groundSource r.cause r.original.time,
   emit "2308-heir-has-effectively-challenged-the-actual-disclaimer" subject
    "Der Erbe hat die konkrete Ausschlagung nach den tatsächlich geprüften Zuständigkeits-, Form- und Fristvorschriften angefochten."
    groundSource (r.heirAvoidance notice targets authorized) (some notice.time)]

namespace Examples

open CompulsoryShareBasics.Examples (anna heir probate)
open CompulsoryShareElections (BurdenedAppointment BurdenKnowledge)
open TestamentaryLegacyAllocation (Legacy)
open TestamentaryLegacyElection (ElectiveGift)

private def inheritanceContext : InheritanceAcceptance.Context :=
  ⟨probate.id,"Anfechtung der Ausschlagung",probate.decedent,probate.estate,anna.beneficiary.id,
    probate.fallAt,probate.asOf,.yes,.yes⟩

private def initialGround : InheritanceAcceptance.Ground := {
  id := "Grund H11"
  kind := .testament
  directlyCalled := .yes
  knewDevolution := .at 170
  knewBasis := .at 175
  courtNotificationOfThisDisposition := .at 180
  decedentLastDomicileOnlyAbroad := .no
  heirAbroadAtStart := .no
  stayAssessedAt := some 200
  deadline := {
    appliesFrom := some 200
    period := some .sixWeeks
    firstAfterRegularEnd := some 300
    regularBoundaryEstablished := .yes
    forceMajeureProtection := .no
    incapacityProtection := .no } }

private def originalAct : ActionEvent := {
  id := "Gerichtliche Ausgangsausschlagung G11"
  estate := probate.estate
  heir := anna.beneficiary.id
  kind := .disclaim
  declaredAt := 260
  time := 270
  scope := .specified [initialGround.id]
  happened := .yes
  actor := .heir
  actorAuthorized := .yes
  conditioned := .no
  fixedToTime := .no
  toProbateCourt := .yes
  form := .probateRecord
  courtRecordUnderBeurkG := .yes }

private def review : HeirElection :=
  let a : BurdenedAppointment := ⟨anna.key,"Testament H42","Erbeinsetzung Sohn und Tochter",initialGround.id,
    "Hinterlassener Erbteil der Tochter","Beschwerendes Vermächtnis W5",.legacyCharge,.yes⟩
  let k : BurdenKnowledge := ⟨anna.key,a.callingGround,a.instrument,a.burdenClause,a.affectedExtent,
    ⟨"Kenntnis von der ursprünglich angeordneten Beschwer",200,.yes⟩,.yes⟩
  ⟨anna,a,⟨inheritanceContext,[initialGround],.yes,.no,[originalAct],.yes⟩,k,originalAct.id⟩

private def will : TestamentaryDesignations.Will := ⟨⟨probate.id,"Beschwertes Vermächtnis",probate.asOf,.yes⟩,
  "Testament A3",probate.decedent,Observed.at 110⟩
private def legacy : Legacy := ⟨⟨⟨will,"Vermächtnis L7",probate.estate,probate.fallAt,.yes,.yes,.unknown,.unknown⟩,
  "Bezeichnetes Vermächtnis der Tochter","Vermächtnis vollständig",.yes⟩,.yes⟩
private def grant : ElectiveGift := ⟨legacy,anna.beneficiary.id,.yes⟩
private def bearer (t : Tick) : TestamentaryLegacyAllocation.Burden.Facts := ⟨
  {legacy with scope.gift.will.review.asOf := t},heir.person,⟨legacy.scope.key,heir.person,.heir,t,.yes⟩,
  .noOtherInstruction ⟨legacy.scope.key,"Zugeordnetes beschwerendes Vermächtnis",.yes⟩⟩
private def renunciation : TestamentaryLegacyElection.Declaration := {
  key := grant.key
  id := "Erklärung der Vermächtnisausschlagung"
  actor := grant.original
  to := heir.person
  choice := .renunciation
  extent := .whole
  authority := .original .yes
  uttered := .at 260
  received := .at 270
  legalReceiptOfThisDeclaration := .yes
  condition := .no
  term := .no
  otherLegallyRelevantRequirements := .yes
  bearerAtReceipt := some (bearer 270) }
private def decision : TestamentaryLegacyElection.Facts := ⟨grant,renunciation,
  some ⟨grant.key,renunciation.id,270,[],.yes⟩,none,none⟩
private def purpose : Legatee := ⟨anna,grant,.ordinary ⟨anna.key,will.id,"Erbausschluss K2",.yes⟩⟩
private def documentedLegacy : LegacyDisclaimer := ⟨purpose,{actualRenunciation := some decision},renunciation.id,false,270⟩

private def inquiry : RelativeClock := {
  decedentLastDomicileOnlyAbroad := .no
  personAbroadAtStart := .no
  stayAssessedAt := some 292
  calendarStart := some 292
  calendarPeriod := some .sixWeeks
  regularFirstAfterEnd := some 350
  regularKnown := .yes
  forceMajeureProtection := .no
  capacityProtection := .no
  estateProtection := .no }

private def on (d : OriginalDisclaimer) (clause : String) : Review :=
  let b : BurdenRemoval := ⟨anna.key,d.legalInstrument,d.legalSubject,d.extent,clause,.legacyCharge,
    ⟨"Rechtlich belegte Beseitigung der konkreten Beschwerung",240,.yes⟩,.yes,.yes,.no⟩
  ⟨d,b,⟨anna.key,d.act,b.removal.name,⟨"Erfahren vom Wegfall",292,.yes⟩,.yes⟩,
    inquiry,⟨some 270,some 1000,.yes⟩⟩

private def challengeHeir := on (.inheritance review) review.appointment.burdenClause
private def challengeLegacy := on (.legacy documentedLegacy) "Nachvermächtnis zu genau dieser Sammlung"
private def probateNotice : ActionEvent := {
  originalAct with
  id := "Anfechtung beim Nachlassgericht"
  declaredAt := 318
  time := 320 }
private def legacyNotice : LegacyNotice := ⟨anna.key,documentedLegacy.event,anna.beneficiary.id,heir.person,
  ⟨"Anfechtung beim Beschwerten",318,.yes⟩,⟨"Rechtlich erheblicher Zugang M8",320,.yes⟩,
  bearer 320,.yes,.yes,.yes⟩
private def lateLegacy : LegacyNotice := {
  legacyNotice with
  issued.atTime := 359
  received.atTime := 360
  preciseBearer := bearer 360 }
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 22000
set_option maxHeartbeats 63000000

theorem a_successful_actual_inheritance_challenge_needs_removed_unknown_burden_and_ordinary_procedure :
    challengeHeir.cause.established &&
    (challengeHeir.heirAvoidance probateNotice .yes .yes).established &&
    ({challengeHeir with removal.knewAboutThisRemovalAtDisclaimer := .yes}.heirAvoidance probateNotice .yes .yes).established false &&
    ({challengeHeir with removal.removal.atTime := 280}.heirAvoidance probateNotice .yes .yes).established false &&
    (challengeHeir.heirAvoidance {probateNotice with toProbateCourt := .no} .yes .yes).established false &&
    disputed ({challengeHeir with discovery.knowing.atTime := 258}.cause) &&
    disputed ({challengeHeir with discovery.knowing.atTime := 258}.heirAvoidance probateNotice .yes .yes) := by decide

theorem a_legacy_challenge_uses_the_actual_burdened_recipient_and_both_time_limits :
    challengeLegacy.cause.established &&
    ({documentedLegacy with legatee.entitlement := .unknown}.bound).established &&
    (challengeLegacy.legacyAvoidance legacyNotice).established &&
    (challengeLegacy.legacyAvoidance {legacyNotice with addressee := "Nachlassgericht"}).established false &&
    (challengeLegacy.legacyAvoidance lateLegacy).established false &&
    ({challengeLegacy with absolute.firstAfterThirtyYears := some 310}.legacyAvoidance legacyNotice).established false &&
    openGuard (challengeLegacy.legacyAvoidance {legacyNotice with remainingFormalRequirementsUnderCorrespondingApplication := .unknown}) &&
    disputed (challengeLegacy.legacyAvoidance {legacyNotice with received.name := documentedLegacy.event}) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"CPA-" ++ id,description,results,some probate.asOf,[],
    ["Die Ausschlagung und Anfechtung sind jeweils konkrete Ereignisse. Fristen beruhen auf eigens rechtlich bestimmten Grenzen."]⟩

def cases : List PackageCase := [
  row "HEIR-WITH-UNKNOWN-REMOVAL" "Die wirksame Ausschlagung folgt nach Wegfall des beschwerenden Vermächtnisses. Der Pflichtteilsberechtigte erfährt davon erst später und ficht beim Nachlassgericht formgerecht an."
    (challengeHeir.inheritanceFindings probateNotice .yes .yes),
  row "REMOVAL-ONLY-AFTER-DISCLAIMER" "Die konkret wirksame Beseitigung der Beschwerung tritt erst nach der Ausschlagung ein."
    ({challengeHeir with removal.removal.atTime := 280}.inheritanceFindings probateNotice .yes .yes),
  row "REMOVAL-ALREADY-KNOWN" "Die Person kannte den Wegfall der konkreten Beschwerung bei ihrer Ausschlagung bereits."
    ({challengeHeir with removal.knewAboutThisRemovalAtDisclaimer := .yes}.inheritanceFindings probateNotice .yes .yes),
  row "PREEXISTING-KNOWLEDGE-CONTRADICTS-RECORD" "Die belegte Kenntnis liegt vor der Ausschlagung. Die andere Ermittlung bescheinigt zum Ausschlagungszeitpunkt Unkenntnis."
    ({challengeHeir with discovery.knowing.atTime := 258}.inheritanceFindings probateNotice .yes .yes),
  row "LEGACY-CHALLENGE-TO-THE-BURDENED-PERSON" "Die pflichtteilsberechtigte Person ficht die konkrete Ausschlagung des beschwerten Vermächtnisses nach späterer Kenntnis gegenüber dem zugeordneten Beschwerten an."
    (challengeLegacy.legacyFindings legacyNotice),
  row "LEGACY-CHALLENGE-TO-A-DIFFERENT-RECIPIENT" "Die Anfechtung des Vermächtnisses richtet sich an das Nachlassgericht. Der Beschwerte ist eine andere bezeichnete Person."
    (challengeLegacy.legacyFindings {legacyNotice with addressee := "Nachlassgericht"}),
  row "LEGACY-CHALLENGE-IS-LATE" "Der Beschwerte empfängt die Anfechtung erst nach Ende der konkret ermittelten relativen Frist."
    (challengeLegacy.legacyFindings lateLegacy),
  row "LEGACY-CHALLENGE-WITHOUT-FORM-ASSESSMENT" "Adresse und Frist sind geklärt. Die entsprechende Anwendung der sonst für die Erklärung einschlägigen formellen Anforderungen ist offen."
    (challengeLegacy.legacyFindings {legacyNotice with remainingFormalRequirementsUnderCorrespondingApplication := .unknown})]

end Examples

def package : Package := ⟨"compulsory-share-disclaimer-avoidance",
  "Anfechtung der Ausschlagung nach unbekanntem Wegfall einer Belastung gemäß § 2308 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareDisclaimerAvoidance
