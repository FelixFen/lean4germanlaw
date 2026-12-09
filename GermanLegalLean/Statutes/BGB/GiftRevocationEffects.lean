import GermanLegalLean.Statutes.BGB.GiftRevocationGrounds

namespace GermanLegalLean.BGB.GiftRevocationEffects

open AvoidanceGrounds (Moment Observation)
open GiftAgreementAndForm (GiftRef Review)
open GiftDefectLiability (GiftEvidence)
open GiftRevocationGrounds (RevocationGround)

abbrev declarationSource := "bgb.531.1.1.declaration-to-donee"
abbrev restitutionSource := "bgb.531.2.1.recovery-under-unjust-enrichment"
abbrev forgivenessSource := "bgb.532.1.forgiveness-by-donor"
abbrev lapseSource := "bgb.532.1.one-year-after-qualifying-knowledge"
abbrev deathSource := "bgb.532.2.no-revocation-after-death-of-donee"
abbrev waiverSource := "bgb.533.1.waiver-only-after-knowledge-of-ingratitude"
abbrev dutySource := "bgb.534.1.gift-in-discharge-of-moral-duty"
abbrev proprietySource := "bgb.534.1.gift-in-discharge-of-propriety"
abbrev protectedRevocationSource := "bgb.534.1.revocation-excluded"
abbrev protectedRecoverySource := "bgb.534.1.recovery-excluded"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := premise source label .unknown
private def verification (source label : String) : Evidence → Guard
  | .yes => premise source label .yes
  | .disputed => premise source label .disputed
  | _ => gap source label

private def earlier (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

structure RightRef where
  gift : GiftRef
  holder : String
  ground : String
  deriving BEq, Repr

def RightRef.scope (r : RightRef) (review : Review) (source : String) : Guard := .all [review.scope [source],
  .check "Schenkung, Parteien, widerrufsberechtigte Person und Grund der Prüfung sind bestimmt"
    (r.gift == review.ref && !r.holder.isEmpty && !r.ground.isEmpty)]

inductive Entitlement where
  | assessed (right : RightRef) (time : Moment) (underSection530 : Evidence)
  | fromConduct (ground : RevocationGround) (gift : GiftEvidence)
  | unknown | disputed
  deriving Repr

structure Examination where
  review : Review
  right : RightRef
  atTime : Moment
  entitlement : Entitlement := .unknown
  deriving Repr

def Examination.scope (e : Examination) (source : String) : Guard := .all [e.right.scope e.review source,
  .check "Der maßgebliche Zeitpunkt liegt bis zur Auswertung vor" (e.atTime.noLaterThan e.review.asOf)]

def Examination.basis (e : Examination) : Guard := .all [e.scope declarationSource,
  match e.entitlement with
  | .assessed key time qualifies =>
    if key == e.right && sameMoment time e.atTime then
      premise declarationSource "Grundtatbestand und Berechtigung nach § 530 sind für diese Person und diesen Vorgang eigenständig geklärt" qualifies
    else gap declarationSource "Rechtliche Einordnung des bezeichneten Widerrufsgrunds muss zur Person und zum Zugang passen"
  | .fromConduct g gift =>
    let act := match g with
      | .donor v => v.actId
      | .heir v => v.actId
    if g.claimant == e.right.holder && act == e.right.ground then g.applies {e.review with asOf := e.atTime} gift
    else gap declarationSource "Beurteilte schwere Verfehlung oder Tat und berechtigte Person sind der Erklärung zugeordnet"
  | .unknown => gap declarationSource "Rechtliche Berechtigung und Grund des Widerrufs nach § 530"
  | .disputed => premise declarationSource "Rechtliche Berechtigung und Grund des Widerrufs nach § 530 sind streitig" .disputed]

/-- A confirmed first event or a checked absence through a particular time. -/
inductive EventPosition where
  | first (time : Moment) (qualifiedAndFirst : Evidence)
  | absentThrough (time : Moment) (coverageEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure EventFile where
  right : RightRef
  person : String
  position : EventPosition := .unknown
  deriving Repr

def EventFile.belongsTo (f : EventFile) (e : Examination) (person : String) : Bool :=
  f.right == e.right && f.person == person

/-- Equal time marks do not determine the sequence of separate acts. -/
def EventFile.before (f : EventFile) (e : Examination) (person source label : String) : Guard :=
  if !f.belongsTo e person then gap source "Ereignisakte betrifft genau diese Person, Schenkung und denselben Widerrufsgrund"
  else .all [e.scope source,
    match f.position with
    | .first time .yes =>
      if !time.noLaterThan e.review.asOf then gap source (label ++ " ist bis zur Auswertung zu belegen")
      else if sameMoment time e.atTime then gap source (label ++ " hat dieselbe Zeitmarke. Die Reihenfolge bleibt offen.")
      else .check (label ++ " vor dem maßgeblichen Zeitpunkt") (earlier time e.atTime)
    | .absentThrough closing .yes =>
      if e.atTime.noLaterThan closing && closing.noLaterThan e.review.asOf then
        premise source (label ++ " bis zum maßgeblichen Zeitpunkt") .no
      else gap source (label ++ " im nicht abgeschlossenen Zeitraum")
    | .first _ .disputed | .absentThrough _ .disputed | .disputed => premise source label .disputed
    | _ => gap source label]

structure YearDocket where
  right : RightRef
  firstCompleteKnowledge : EventFile
  declarationPlace : Option String := none
  placeLegallyEstablished : Evidence := .unknown
  holidays : Deadlines.Holidays := []
  noAdditionalTimingIssues : Evidence := .unknown
  deriving Repr

def YearDocket.elapsed (d : YearDocket) (e : Examination) : Guard :=
  if d.right != e.right || !d.firstCompleteKnowledge.belongsTo e e.right.holder then
    gap lapseSource "Jahresfrist gehört zu dieser Schenkung, diesem Grund und der berechtigten Person"
  else .all [e.scope lapseSource,
    match d.firstCompleteKnowledge.position with
    | .absentThrough .. => d.firstCompleteKnowledge.before e e.right.holder lapseSource
        "Vollständige Kenntnis vom Eintritt der Voraussetzungen des Widerrufsrechts"
    | .first trigger .yes =>
      if !trigger.noLaterThan e.review.asOf then gap lapseSource "Erstkenntnis ist bis zum Aktenhorizont belegt"
      else if d.noAdditionalTimingIssues != .yes then
        verification lapseSource "Weitere Fristfragen sind für diese Akte geklärt" d.noAdditionalTimingIssues
      else match Deadlines.periodEnd trigger.day .event (.years 1) with
      | .ok raw => .all [
          .atom ⟨s!"Belegte Erstkenntnis am {trigger.display}. Gesetzlicher Ausgangstag nach einem Jahr ist {Deadlines.dateText raw.lastDay}.",
            .yes,.comparison,Deadlines.scopeSource :: raw.sources⟩,
          if (compare e.atTime.day raw.lastDay).isLE then .check "Der gesetzliche Ausgangstag ist noch nicht überschritten" false
          else if d.placeLegallyEstablished != .yes then
            verification lapseSource "Maßgeblicher Ort für § 193 zur Frist für die Erklärung" d.placeLegallyEstablished
          else match (Deadlines.adjustEnd .period raw (.declaration d.declarationPlace) d.holidays 7).exclusiveBoundary with
          | some boundary => .atom ⟨s!"Erster Tag nach angepasster Frist ist {Deadlines.dateText boundary}. Prüfung am {e.atTime.display}.",
              if (compare boundary e.atTime.day).isLE then .yes else .no,
              .comparison,[lapseSource,Deadlines.workingSource]⟩
          | none => gap lapseSource "Nächster Werktag am beurteilten Erklärungsort bleibt offen. Der Lauf sucht bis zu sieben Tage."]
      | .error _ => gap lapseSource "Kalendergrenze der Jahresfrist"
    | .first _ .disputed | .disputed => premise lapseSource "Erstkenntnis aller rechtlich relevanten Voraussetzungen ist streitig" .disputed
    | _ => gap lapseSource "Erstkenntnis aller rechtlich relevanten Voraussetzungen und Jahresfrist"]

structure Declaration where
  right : RightRef
  document : String
  declarant : String
  addressee : String
  issued : Observation := .unknown
  received : Observation := .unknown
  concernsThisRevocation : Evidence := .unknown
  legallyReceivedInThisCapacity : Evidence := .unknown
  deriving Repr

def Declaration.qualified (d : Declaration) (e : Examination) : Guard := .all [e.scope declarationSource,
  .check "Die Widerrufserklärung gehört zu genau diesem Recht und stammt von der bezeichneten Person"
    (d.right == e.right && d.declarant == e.right.holder && !d.document.isEmpty),
  .check "Die Erklärung richtet sich an den Beschenkten dieser Schenkung" (d.addressee == e.right.gift.donee),
  premise declarationSource "Die konkrete Erklärung enthält den Widerruf dieser Schenkung" d.concernsThisRevocation,
  d.issued.seen e.review.asOf "Die benannte Erklärung ist tatsächlich abgegeben" [declarationSource],
  d.received.seen e.review.asOf "Die benannte Erklärung ist tatsächlich zugegangen" [declarationSource],
  premise declarationSource "Der Zugang dieser Erklärung beim Beschenkten ist rechtlich maßgeblich"
    d.legallyReceivedInThisCapacity,
  match d.issued.when?, d.received.when? with
  | some issued, some received => .all [
      .check "Abgabe liegt spätestens beim zugeordneten Zugang" (issued.noLaterThan received),
      .check "Die Ausschlussgründe werden genau zum tatsächlichen Zugang geprüft" (sameMoment received e.atTime)]
  | _, _ => gap declarationSource "Rechtlich zugeordneter Zugang als Prüfzeitpunkt"]

structure Waiver where
  right : RightRef
  maker : String
  identifier : String
  operative : Observation := .unknown
  ingratitudeKnown : EventFile
  otherwiseLegalWaiver : Evidence := .unknown
  deriving Repr

def Waiver.allowedAtAct (w : Waiver) (e : Examination) : Guard := .all [e.scope waiverSource,
  .check "Der Verzicht ist für die Person und den genau bezeichneten Widerrufsgrund zugeordnet"
    (w.right == e.right && w.maker == e.right.holder && !w.identifier.isEmpty),
  w.operative.seen e.atTime "Der tatsächlich erklärte Verzicht ist am Bezugspunkt eingetreten" [waiverSource],
  match w.operative.when? with
  | some operative => w.ingratitudeKnown.before {e with atTime := operative} w.maker waiverSource
      "Kenntnis des vorgeworfenen Undanks"
  | none => gap waiverSource "Zeitpunkt des zugeordneten Verzichts"]

def Waiver.effective (w : Waiver) (e : Examination) : Guard := .all [w.allowedAtAct e,
  premise waiverSource "Die konkrete Verzichtserklärung ist im Übrigen rechtlich wirksam"
    w.otherwiseLegalWaiver]

inductive WaiverFile where
  | waiver (entry : Waiver) (otherCandidatesExcluded : Evidence)
  | noWaiver (right : RightRef) (reviewedThrough : Moment) (coverageEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def WaiverFile.excludes (f : WaiverFile) (e : Examination) : Guard :=
  match f with
  | .waiver w closed =>
    if w.right != e.right || w.maker != e.right.holder then gap waiverSource "Verzicht gehört zu dieser Person und diesem Recht"
    else if w.operative.when?.any (sameMoment e.atTime) then gap waiverSource "Die Reihenfolge von Widerruf und Verzicht bleibt offen"
    else
      let candidate := w.effective e
      if candidate.established false && closed != .yes then
        verification waiverSource "Andere mögliche Verzichtserklärungen sind bis zum Widerruf untersucht" closed
      else candidate
  | .noWaiver key time covered =>
    EventFile.before ⟨key,e.right.holder,.absentThrough time covered⟩ e e.right.holder waiverSource
      "Ein gegenüber diesem Widerrufsrecht beachtlicher Verzicht"
  | .unknown => gap waiverSource "Verzicht für diese Person und diesen Widerrufsgrund"
  | .disputed => premise waiverSource "Verzicht für diese Person und diesen Widerrufsgrund ist streitig" .disputed

structure GiftReason where
  ref : GiftRef
  actuallyMadeGift : Evidence := .unknown
  accomplishedMoralDuty : Evidence := .unknown
  accomplishedPropriety : Evidence := .unknown
  deriving Repr

def GiftReason.scope (f : GiftReason) (review : Review) (source : String) : Guard := .all [review.scope [source],
  if f.ref == review.ref then premise source "Die konkrete Leistung ist eine bewirkte Schenkung" f.actuallyMadeGift
  else gap source "Die rechtliche Zweckprüfung betrifft die tatsächlich untersuchte Schenkung"]

def GiftReason.moralDuty (f : GiftReason) (review : Review) : Guard :=
  if f.ref != review.ref then f.scope review dutySource
  else .all [f.scope review dutySource,
    premise dutySource "Durch diese konkrete Schenkung wird einer sittlichen Pflicht entsprochen" f.accomplishedMoralDuty]

def GiftReason.propriety (f : GiftReason) (review : Review) : Guard :=
  if f.ref != review.ref then f.scope review proprietySource
  else .all [f.scope review proprietySource,
    premise proprietySource "Durch diese konkrete Schenkung wird einer auf den Anstand zu nehmenden Rücksicht entsprochen"
      f.accomplishedPropriety]

def GiftReason.protectedGift (f : GiftReason) (review : Review) : Guard :=
  .any [f.moralDuty review,f.propriety review]

structure Bars where
  forgiveness : EventFile
  deathOfDonee : EventFile
  year : YearDocket
  waiver : WaiverFile := .unknown
  giftReason : GiftReason
  deriving Repr

def Bars.forgiven (f : Bars) (e : Examination) : Guard :=
  f.forgiveness.before e e.right.gift.donor forgivenessSource "Verzeihung des Schenkers gegenüber dem Beschenkten"

def Bars.doneeDied (f : Bars) (e : Examination) : Guard :=
  f.deathOfDonee.before e e.right.gift.donee deathSource "Tod des Beschenkten"

/-- Full knowledge of the facts supporting this particular right includes its
    grounds for ingratitude. The comparison only uses qualified records. -/
def Bars.knowledgeDisputed (f : Bars) (e : Examination) : Bool :=
  match f.waiver, f.year.firstCompleteKnowledge.position with
  | .waiver w _, .first full .yes =>
    if f.year.right != e.right || w.right != e.right || w.maker != e.right.holder ||
        !f.year.firstCompleteKnowledge.belongsTo e e.right.holder ||
        !w.ingratitudeKnown.belongsTo e e.right.holder || !full.noLaterThan e.review.asOf then false
    else match w.ingratitudeKnown.position with
    | .first first .yes => first.noLaterThan e.review.asOf && earlier full first
    | .absentThrough closing .yes => closing.noLaterThan e.review.asOf && full.noLaterThan closing
    | _ => false
  | _, _ => false

private def disputedKnowledge : Guard :=
  .fact "Vollständige Kenntnis und Kenntnis vom Undank betreffen denselben Widerrufsgrund und widersprechen sich zeitlich"
    .disputed [lapseSource,waiverSource]

def Bars.lapsed (f : Bars) (e : Examination) : Guard :=
  if f.knowledgeDisputed e then disputedKnowledge else f.year.elapsed e

def Bars.waiverExcludes (f : Bars) (e : Examination) : Guard :=
  if f.knowledgeDisputed e then disputedKnowledge else f.waiver.excludes e

def Bars.excluded (f : Bars) (e : Examination) : Guard := .any
  [f.forgiven e, f.lapsed e, f.doneeDied e, f.waiverExcludes e, f.giftReason.protectedGift e.review]

def Declaration.revokes (d : Declaration) (e : Examination) (f : Bars) : Guard :=
  .all [e.basis,d.qualified e,.deny (f.excluded e)]

def Declaration.recoveryByEnrichment (d : Declaration) (e : Examination) (f : Bars) : Guard :=
  d.revokes e f

private def finding (id text : String) (subject : GiftRef) (sources : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"gift-revocation-" ++ id,sources,subject.transaction ++ " · " ++ subject.subject,text,guard,
    if guard.established then time else none⟩

def Declaration.findings (d : Declaration) (e : Examination) (f : Bars) : List (Branch String) := [
  finding "declaration-to-donee" "Der Widerruf wurde für die bezeichnete Schenkung tatsächlich gegenüber dem Beschenkten erklärt."
    e.right.gift [declarationSource] (d.qualified e) e.atTime.tick?,
  finding "gift-revoked" "Der Widerruf greift für die konkret bezeichnete Schenkung."
    e.right.gift [declarationSource,forgivenessSource,lapseSource,deathSource,waiverSource,protectedRevocationSource]
    (d.revokes e f) e.atTime.tick?,
  finding "enrichment-after-revocation" "Der Widerruf eröffnet die Prüfung eines Herausgabeanspruchs nach Bereicherungsrecht."
    e.right.gift [restitutionSource] (d.recoveryByEnrichment e f) e.atTime.tick?]

def Bars.findings (f : Bars) (e : Examination) : List (Branch String) := [
  finding "forgiveness-excludes" "Die bezeugte Verzeihung des Schenkers schließt den Widerruf aus."
    e.right.gift [forgivenessSource] (f.forgiven e) e.atTime.tick?,
  finding "one-year-elapsed" "Zum maßgeblichen Zeitpunkt ist seit der einschlägigen Erstkenntnis ein Jahr verstrichen."
    e.right.gift [lapseSource] (f.lapsed e) e.atTime.tick?,
  finding "donee-died-before-act" "Der Tod des Beschenkten liegt vor dem maßgeblichen Zeitpunkt. Der Widerruf ist ausgeschlossen."
    e.right.gift [deathSource] (f.doneeDied e) e.atTime.tick?,
  finding "waiver-excludes" "Ein zulässiger und im Übrigen wirksamer Verzicht ist für das konkret bezeichnete Widerrufsrecht belegt."
    e.right.gift [waiverSource] (f.waiverExcludes e) e.atTime.tick?]

def GiftReason.findings (f : GiftReason) (review : Review) : List (Branch String) := [
  finding "moral-duty-in-scope" "Die Zuwendung entspricht der konkret beurteilten sittlichen Pflicht."
    f.ref [dutySource] (f.moralDuty review),
  finding "propriety-in-scope" "Die Zuwendung entspricht der konkret beurteilten Rücksicht des Anstands."
    f.ref [proprietySource] (f.propriety review),
  finding "protected-revocation-excluded" "Diese Schenkung unterliegt nach § 534 keinem Widerruf."
    f.ref [protectedRevocationSource] (f.protectedGift review),
  finding "protected-recovery-excluded" "Diese Schenkung unterliegt nach § 534 keiner schenkungsrechtlichen Rückforderung."
    f.ref [protectedRecoverySource] (f.protectedGift review)]

theorem establishedBarRefutesTheRevocation (d : Declaration) (e : Examination) (f : Bars)
    (bar : (f.excluded e).established = true) : (d.revokes e f).established false = true := by
  simp [Declaration.revokes, Guard.all, Guard.deny, Guard.established, bar]

namespace Examples

open Std.Time

private def day (year : Year.Offset) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year 12 d, sec⟩
private def gift : GiftRef := ⟨"Zuwendung S17", "Ula", "Mara", "Notensammlung"⟩
private def horizon := day 2027 21
private def review : Review := ⟨gift,horizon,.yes⟩
private def key : RightRef := ⟨gift,gift.donor,"Vorgang V17"⟩
private def examine (t : Moment) : Examination := ⟨review,key,t,.assessed key t .yes⟩
private def closed (r : RightRef) (person : String) (through : Moment) : EventFile :=
  ⟨r,person,.absentThrough through .yes⟩
private def first (r : RightRef) (person : String) (time : Moment) : EventFile :=
  ⟨r,person,.first time .yes⟩
private def closedYear : YearDocket := {
  right := key, firstCompleteKnowledge := first key key.holder (day 2026 11),
  declarationPlace := some "Ort der Erklärung", placeLegallyEstablished := .yes,
  holidays := [⟨(day 2027 13).day,"Ort der Erklärung",.no⟩], noAdditionalTimingIssues := .yes }
private def caseOnTime := examine (day 2027 13 86399)
private def caseAfter := examine (day 2027 14)
private def reasons : GiftReason := ⟨gift,.yes,.no,.no⟩
private def clearBars : Bars := ⟨closed key gift.donor horizon, closed key gift.donee horizon, closedYear,
  .noWaiver key horizon .yes, reasons⟩
private def letter (e : Examination) : Declaration := ⟨key,"Erklärung S17",gift.donor,gift.donee,
  .occurred (day 2027 11),.occurred e.atTime,.yes,.yes⟩
private def pardoned := {clearBars with forgiveness := first key gift.donor (day 2027 12)}
private def death := {clearBars with deathOfDonee := first key gift.donee (day 2027 13)}
private def simultaneous := {death with deathOfDonee := first key gift.donee caseOnTime.atTime}
private def waived : Waiver := ⟨key,key.holder,"Verzicht W1",.occurred (day 2027 12),
  first key key.holder (day 2026 11),.yes⟩
private def premature := {waived with operative := .occurred (day 2026 10)}
private def conflictingKnowledge := {clearBars with
  waiver := .waiver {waived with ingratitudeKnown := first key key.holder (day 2027 13)} .yes}
private def protection := {reasons with accomplishedMoralDuty := .yes}
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem actualReceiptStartsTheEffectAndEnrichmentRoute :
  ((letter caseOnTime).revokes caseOnTime clearBars).established = true ∧
  ((letter caseOnTime).recoveryByEnrichment caseOnTime clearBars).established = true ∧
  ({letter caseOnTime with addressee := "Nicht der Beschenkte"}.revokes caseOnTime clearBars).established false = true ∧
  openBy ({letter caseOnTime with received := .unknown}.revokes caseOnTime clearBars) = true ∧
  ({letter caseOnTime with received := .occurred (day 2027 14)}.revokes caseOnTime clearBars).established false = true := by decide

theorem expiryUsesFirstCompleteKnowledgeAndLocalWorkingDay :
  (clearBars.lapsed caseOnTime).established false = true ∧
  (clearBars.lapsed caseAfter).established = true ∧
  ((letter caseAfter).revokes caseAfter clearBars).established false = true ∧
  openBy ({closedYear with holidays := []}.elapsed caseAfter) = true ∧
  openBy ({closedYear with firstCompleteKnowledge := first key "Andere Person" (day 2026 11)}.elapsed caseAfter) = true ∧
  openBy ({closedYear with firstCompleteKnowledge := first key "Andere Person" (day 2027 12)}.elapsed caseAfter) = true := by decide

theorem forgivenessAndDeathIndependentlyExcludeRevocation :
  (pardoned.forgiven caseOnTime).established = true ∧
  ((letter caseOnTime).revokes caseOnTime {pardoned with year := {closedYear with holidays := []}}).established false = true ∧
  (death.doneeDied caseOnTime).established = true ∧
  ((letter caseOnTime).revokes caseOnTime death).established false = true ∧
  openBy (simultaneous.doneeDied caseOnTime) = true ∧
  openBy ({death with deathOfDonee := first key gift.donor (day 2027 13)}.doneeDied caseOnTime) = true := by decide

theorem waiverUsesItsOwnQualificationTime :
  (waived.allowedAtAct caseOnTime).established = true ∧
  (premature.allowedAtAct caseOnTime).established false = true ∧
  ((letter caseOnTime).revokes caseOnTime {clearBars with waiver := .waiver waived .unknown}).established false = true ∧
  ((letter caseOnTime).revokes caseOnTime {clearBars with waiver := .waiver premature .yes}).established = true ∧
  openBy ((letter caseOnTime).revokes caseOnTime {clearBars with waiver := .waiver premature .no}) = true := by decide

theorem inconsistentKnowledgeDoesNotSustainTheWaiverOrItsRejection :
  conflictingKnowledge.knowledgeDisputed caseOnTime = true ∧
  openBy (conflictingKnowledge.lapsed caseOnTime) = true ∧
  openBy (conflictingKnowledge.waiverExcludes caseOnTime) = true ∧
  openBy ((letter caseOnTime).revokes caseOnTime conflictingKnowledge) = true ∧
  ((letter caseOnTime).revokes caseOnTime {conflictingKnowledge with forgiveness := pardoned.forgiveness}).established false = true := by decide

theorem eitherProtectedPurposeBlocksBothGiftRemedies :
  (protection.moralDuty review).established = true ∧
  ({reasons with accomplishedPropriety := .yes}.protectedGift review).established = true ∧
  ((letter caseOnTime).revokes caseOnTime {clearBars with giftReason := protection}).established false = true ∧
  ((letter caseOnTime).recoveryByEnrichment caseOnTime {clearBars with giftReason := protection}).established false = true ∧
  openBy ({reasons with accomplishedMoralDuty := .unknown}.protectedGift review) = true ∧
  openBy ({reasons with ref := {gift with transaction := "Andere Schenkung"}}.protectedGift review) = true := by decide

open GiftDefectLiability.Examples (freelyGiven)

private def donorGround := GiftRevocationGrounds.Examples.donor
private def conductReview := GiftDefectLiability.Examples.review
private def factTime := conductReview.asOf
private def conductKey : RightRef := ⟨conductReview.ref,conductReview.ref.donor,donorGround.actId⟩
private def action : Examination := ⟨conductReview,conductKey,factTime,.fromConduct (.donor donorGround) freelyGiven⟩
private def actionWith (ground : GiftRevocationGrounds.DonorGround) : Examination :=
  {action with entitlement := .fromConduct (.donor ground) freelyGiven}
private def actionBars : Bars := ⟨closed conductKey conductKey.gift.donor factTime,
  closed conductKey conductKey.gift.donee factTime,
  {right := conductKey, firstCompleteKnowledge := first conductKey conductKey.holder (day 2026 12), noAdditionalTimingIssues := .yes},
  .noWaiver conductKey factTime .yes,⟨conductKey.gift,.yes,.no,.no⟩⟩
private def actionDocument : Declaration := ⟨conductKey,"Widerruf V67",conductKey.holder,conductKey.gift.donee,
  .occurred (day 2026 18),.occurred factTime,.yes,.yes⟩

theorem statutoryBasisAndDeclarationMustBeForTheSameGroundAndHolder :
  (actionDocument.revokes action actionBars).established = true ∧
  (actionDocument.revokes (actionWith {donorGround with constitutesGrossIngratitudeByDonee := .no}) actionBars).established false = true ∧
  openBy (actionDocument.revokes (actionWith {donorGround with actId := "Anderer Vorfall"}) actionBars) = true := by decide

private def demo (id description : String) (e : Examination) (d : Declaration) (f : Bars) : PackageCase :=
  ⟨"gift-revocation-effects-" ++ id,description,d.findings e f ++ f.findings e ++ f.giftReason.findings e.review,
    e.review.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "receipt-on-adjusted-final-day" "Der 11. Dezember 2027 ist ein Samstag. Die Frist endet nach bezeugter Feiertagslage am Montag. Die zugeordnete Erklärung geht in dessen letzter Sekunde zu."
    caseOnTime (letter caseOnTime) clearBars,
  demo "receipt-after-year" "Die Erklärung ist abgegeben. Der erste rechtlich maßgebliche Zugang erfolgt zu Beginn des nächsten Tages nach der berechneten Frist."
    caseAfter (letter caseAfter) clearBars,
  demo "local-holiday-unknown" "Für den maßgeblichen Ort liegt kein vollständiger Feiertagsbefund vor."
    caseAfter (letter caseAfter) {clearBars with year := {closedYear with holidays := []}},
  demo "recipient-is-not-donee" "Dieselbe Erklärung wird einer anderen Person gegenüber abgegeben."
    caseOnTime {letter caseOnTime with addressee := "Nicht der Beschenkte"} clearBars,
  demo "receipt-still-open" "Der Vorgang der Abgabe ist belegt. Ob und wann die zugeordnete Erklärung zugegangen ist, bleibt offen."
    caseOnTime {letter caseOnTime with received := .unknown} clearBars,
  demo "donor-forgave" "Der Schenker hat dem Beschenkten vor dem Zugang der Erklärung für den zugeordneten Vorfall verziehen."
    caseOnTime (letter caseOnTime) pardoned,
  demo "donee-died" "Der Beschenkte ist vor dem maßgeblichen Zugang tatsächlich gestorben."
    caseOnTime (letter caseOnTime) death,
  demo "relative-order-unknown" "Tod und Zugang liegen auf derselben Zeitmarke. Die Akte legt ihre Reihenfolge nicht fest."
    caseOnTime (letter caseOnTime) simultaneous,
  demo "waiver-after-knowledge" "Der zugeordnete Verzicht wurde nach Kenntnis vom Undank und vor dem Zugang des Widerrufs wirksam erklärt."
    caseOnTime (letter caseOnTime) {clearBars with waiver := .waiver waived .yes},
  demo "waiver-before-knowledge" "Der einzige geprüfte Verzicht wurde vor Kenntnis vom Undank erklärt. Die Akte schließt weitere Verzichtserklärungen aus."
    caseOnTime (letter caseOnTime) {clearBars with waiver := .waiver premature .yes},
  demo "conflicting-knowledge" "Die Akte belegt vollständige Kenntnis schon im Vorjahr, datiert die erstmalige Kenntnis vom Undank für denselben Vorfall aber erst nach dem Verzicht."
    caseOnTime (letter caseOnTime) conflictingKnowledge,
  demo "moral-duty-protects-the-gift" "Die konkrete Schenkung entsprach nach der Fallbeurteilung einer sittlichen Pflicht."
    caseOnTime (letter caseOnTime) {clearBars with giftReason := protection},
  demo "propriety-protects-the-gift" "Die konkrete Schenkung entsprach nach der Fallbeurteilung einer Rücksicht des Anstands."
    caseOnTime (letter caseOnTime) {clearBars with giftReason := {reasons with accomplishedPropriety := .yes}},
  demo "qualifying-misconduct-to-actual-receipt" "Schwere Verfehlung und grober Undank werden für den zugeordneten tatsächlichen Zugang geprüft."
    action actionDocument actionBars,
  demo "incorrectly-assigned-misconduct" "Die beurteilte schwere Verfehlung gehört zu einem anderen Vorfall."
    (actionWith {donorGround with actId := "Anderer Vorfall"})
    actionDocument actionBars]

end Examples

def package : Package := ⟨"gift-revocation-effects", "Ausübung, Ausschluss und Folgen des Schenkungswiderrufs", Examples.cases⟩

end GermanLegalLean.BGB.GiftRevocationEffects
