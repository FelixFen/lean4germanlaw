import GermanLegalLean.Statutes.BGB.PerformancePlaceAndTime

namespace GermanLegalLean.BGB.PerformanceDeposit

open PerformancePlaceAndTime (Case PlaceFacts)
open PerformanceBreach (Occurrence Record)

abbrev throughDefault := "bgb.372.1.deposit-during-creditors-delay"
abbrev throughPersonalReason := "bgb.372.2.deposit-for-creditors-personal-obstacle"
abbrev throughUnknownCreditor := "bgb.372.2.deposit-for-nonnegligent-uncertainty"
abbrev counterperformanceDeposit := "bgb.373.1.release-may-depend-on-counterperformance"
abbrev requiredPlace := "bgb.374.1.1.deposit-office-at-place-of-performance"
abbrev wrongPlaceDamage := "bgb.374.1.1.damages-from-deposit-at-another-office"
abbrev notificationDuty := "bgb.374.2.1.notify-creditor-without-culpable-delay"
abbrev notificationDamages := "bgb.374.2.1.damage-from-omitting-notice"
abbrev notificationException := "bgb.374.2.2.notice-may-be-omitted-if-impracticable"
abbrev postalEffect := "bgb.375.1.effects-relate-back-to-posting"
abbrev returnRight := "bgb.376.1.1.debtor-may-withdraw-deposit"
abbrev waiver := "bgb.376.2.1.excluded-by-waiver-to-office"
abbrev acceptance := "bgb.376.2.2.excluded-by-acceptance-to-office"
abbrev judgment := "bgb.376.2.3.excluded-by-judgment-presented-to-office"
abbrev noAttachment := "bgb.377.1.1.withdrawal-right-immune-from-attachment"
abbrev insolvencyRestriction := "bgb.377.2.1.debtor-cannot-exercise-during-insolvency"
abbrev discharge := "bgb.378.1.discharge-if-withdrawal-excluded"

inductive DepositKind where
  | money | securities | otherDocument | valuable
  | outside | unknown | disputed
  deriving Repr

def DepositKind.eligible : DepositKind → Evidence
  | .money | .securities | .otherDocument | .valuable => .yes
  | .outside => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure Submission where
  deposit : String
  obligation : CreditorDefault.Performance
  object : String
  kind : DepositKind
  submittedBy : String
  publicOffice : String
  reachedOffice : Occurrence
  designatedPublicOffice : Evidence := .unknown
  isDepositOfThisOwedObject : Evidence := .unknown
  depositedForThisCreditorPosition : Evidence := .unknown
  deriving Repr

def Submission.targeted (d : Submission) (c : Case) (src : String) : Guard := .all [
  c.scope src,
  .check "Hinterlegung ist mit Schuldverhältnis, Schuldner, Gegenstand und öffentlicher Stelle verbunden"
    (d.obligation == c.key && d.submittedBy == c.key.debtor && !d.deposit.isEmpty && !d.object.isEmpty &&
      !d.publicOffice.isEmpty && c.created.atTime ≤ d.reachedOffice.atTime && d.reachedOffice.atTime ≤ c.asOf),
  .fact "Gegenstand ist Geld, Wertpapier, sonstige Urkunde oder Kostbarkeit"
    d.kind.eligible [src],
  .fact "Entgegennahme durch eine dazu bestimmte öffentliche Stelle ist für diese Hinterlegung belegt"
    d.designatedPublicOffice [src],
  .fact "Hinterlegter Gegenstand entspricht in genau diesem Umfang der geschuldeten Leistung" d.isDepositOfThisOwedObject [src],
  .fact "Hinterlegung erfolgt gerade für die bezeichnete Gläubigerposition auch bei offener Personenidentität"
    d.depositedForThisCreditorPosition [src]]

def Submission.scope (d : Submission) (c : Case) (src : String) : Guard := .all [
  d.targeted c src,d.reachedOffice.observed c.asOf "Tatsächlich bei der Stelle vorgenommene Hinterlegung" [src]]

inductive CreditorDelay where
  | assessed (qualifiesAtDeposit : Evidence)
  | calculated (file : CreditorDefault.Facts)
  | unknown | disputed
  deriving Repr

structure DepositGrounds where
  reachedAt : Tick
  key : CreditorDefault.Performance
  delay : CreditorDelay := .unknown
  otherCreditorPersonalObstacle : Evidence := .unknown
  cannotPerformSafelyDueToThisObstacle : Evidence := .unknown
  creditorIdentityUncertain : Evidence := .unknown
  uncertaintyIsNonnegligent : Evidence := .unknown
  cannotPerformSafelyDueToUncertainty : Evidence := .unknown
  deriving Repr

def DepositGrounds.scope (g : DepositGrounds) (c : Case) (d : Submission) : Guard :=
  .check "Hinterlegungsgrund ist genau dieser Schuld und der tatsächlichen Hinterlegungszeit zugeordnet"
    (g.key == c.key && g.reachedAt == d.reachedOffice.atTime)

def DepositGrounds.inDelay (g : DepositGrounds) (c : Case) : Guard := match g.delay with
  | .assessed e => .fact "Gläubiger befindet sich bei Hinterlegung im Annahmeverzug" e [throughDefault]
  | .calculated f => .all [
      .check "Annahmeverzug ist für dieselbe Verbindlichkeit und im selben Bewertungsstand geprüft"
        (f.key == c.key && f.asOf == c.asOf),
      f.activeGuard g.reachedAt]
  | .unknown => .fact "Annahmeverzug im Zeitpunkt der Hinterlegung ist offen" .unknown [throughDefault]
  | .disputed => .fact "Annahmeverzug im Zeitpunkt der Hinterlegung ist streitig" .disputed [throughDefault]

def DepositGrounds.personal (g : DepositGrounds) : Guard := .all [
  .fact "Grund liegt in der Person des Gläubigers und ist für diesen Vorgang belegt"
    g.otherCreditorPersonalObstacle [throughPersonalReason],
  .fact "Genau dieser Grund hindert die sichere oder die tatsächliche Leistung"
    g.cannotPerformSafelyDueToThisObstacle [throughPersonalReason]]

def DepositGrounds.identity (g : DepositGrounds) : Guard := .all [
  .fact "Die Person des rechtlich zur Gläubigerposition gehörenden Berechtigten ist ungewiss" g.creditorIdentityUncertain [throughUnknownCreditor],
  .fact "Die Ungewissheit beruht nach der fallbezogenen Prüfung auf keiner Fahrlässigkeit des Schuldners"
    g.uncertaintyIsNonnegligent [throughUnknownCreditor],
  .fact "Genau diese Ungewissheit hindert die sichere oder die tatsächliche Leistung"
    g.cannotPerformSafelyDueToUncertainty [throughUnknownCreditor]]

structure Facts where
  matter : Case
  submission : Submission
  grounds : DepositGrounds
  deriving Repr

def Facts.compatible (f : Facts) (src : String) : Guard := .all [
  f.submission.scope f.matter src,f.grounds.scope f.matter f.submission]

def Facts.valid (f : Facts) (src : String) : Guard := .all [
  f.compatible src, .any [f.grounds.inDelay f.matter,f.grounds.personal,f.grounds.identity]]

private def finding (id : String) (f : Facts) (outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"performance-deposit-" ++ id,refs,f.submission.deposit ++ ", " ++ f.matter.key.obligation,outcome,g,
    if g.established then time else none⟩

def Facts.groundRules (f : Facts) : List (Branch String) :=
  let event := some f.submission.reachedOffice.atTime
  let gate := fun source => Guard.all [f.submission.targeted f.matter source,f.grounds.scope f.matter f.submission]
  [finding "deposit-in-acceptance-default" f
    "Die hinterlegungsfähige Leistung kann für den im Annahmeverzug befindlichen Gläubiger hinterlegt werden."
    [throughDefault] (.all [gate throughDefault,f.grounds.inDelay f.matter]) event,
   finding "deposit-with-personal-obstacle" f
    "Das Hindernis in der Person des Gläubigers trägt die konkrete Hinterlegung."
    [throughPersonalReason] (.all [gate throughPersonalReason,f.grounds.personal]) event,
   finding "deposit-with-nonnegligent-uncertainty" f
    "Die nicht fahrlässige Ungewissheit über die Gläubigerperson trägt die konkrete Hinterlegung."
    [throughUnknownCreditor] (.all [gate throughUnknownCreditor,f.grounds.identity]) event,
   finding "deposit-was-validly-made" f
    "Die nach § 372 zulässige Hinterlegung ist bei der bezeichneten Stelle tatsächlich bewirkt."
    [throughDefault,throughPersonalReason,throughUnknownCreditor] (f.valid throughDefault) event]

structure ExchangeCondition where
  deposit : Facts
  exchangeKey : String
  owedOnlyAgainstNamedCounterperformance : Evidence := .unknown
  restriction : Record Occurrence := {}
  conditionedOnThisCounterperformance : Evidence := .unknown
  deriving Repr

def ExchangeCondition.rules (f : ExchangeCondition) : List (Branch String) :=
  let d := f.deposit
  let src := counterperformanceDeposit
  let power := Guard.all [d.valid src,.check "Den Empfang sperrende Gegenleistung ist konkret bezeichnet" !f.exchangeKey.isEmpty,
    .fact "Schuldner ist in diesem Umfang nur gegen Bewirkung gerade dieser Gegenleistung zur Leistung verpflichtet"
      f.owedOnlyAgainstNamedCounterperformance [src]]
  let imposed := f.restriction.guard "Der Empfang wurde tatsächlich von der Gegenleistung abhängig gemacht" [src] fun event =>
    .all [event.observed d.matter.asOf "Für genau diese Hinterlegung wirksam angegebene Bedingung" [src],
      .fact "Die eingeführte Beschränkung bezieht sich auf genau die bezeichnete Gegenleistung"
        f.conditionedOnThisCounterperformance [src]]
  [finding "may-condition-release-on-counterperformance" d "Der Schuldner kann das Empfangsrecht von der Gegenleistung abhängig machen."
    [src] power (some d.submission.reachedOffice.atTime),
   finding "release-actually-condition-dependent" d "Das Recht zum Empfang wurde tatsächlich an die bezeichnete Gegenleistung gebunden."
    [src] (.all [power,imposed]) (f.restriction.selected.map (·.atTime))]

inductive PerformancePlace where
  | assessed (name : String) (thisObligationsPlace : Evidence)
  | fromRules (facts : PlaceFacts)
  | unknown | disputed
  deriving Repr

structure VenueAssessment where
  deposit : Facts
  place : PerformancePlace := .unknown
  officeLocation : String
  legalDepositOfficeAtThisPlace : Evidence := .unknown
  specificDamageBecauseOfOtherOffice : Evidence := .unknown
  deriving Repr

def VenueAssessment.place? (f : VenueAssessment) : Option String := match f.place with
  | .assessed name .yes => if name.isEmpty then none else some name
  | .fromRules p =>
    if p.case.key == f.deposit.matter.key && p.case.asOf == f.deposit.matter.asOf then p.location else none
  | _ => none

def VenueAssessment.matchesPlace (f : VenueAssessment) : Guard := match f.place? with
  | some name => .all [.check "Diese Stelle befindet sich am maßgeblichen Leistungsort" (f.officeLocation == name),
      .fact "Einordnung dieser konkreten Stelle als rechtlich zuständige Hinterlegungsstelle"
        f.legalDepositOfficeAtThisPlace [requiredPlace]]
  | none => .fact "Rechtlich einschlägiger Leistungsort ist für die konkrete Schuld festgestellt"
      (match f.place with | .disputed | .assessed _ .disputed => .disputed | _ => .unknown) [requiredPlace]

def VenueAssessment.rules (f : VenueAssessment) : List (Branch String) :=
  let d := f.deposit
  let named := Guard.check "Ort der tatsächlichen Hinterlegungsstelle ist bezeichnet" !f.officeLocation.isEmpty
  [finding "debtor-must-deposit-at-office-of-performance-place" d
    "Die Hinterlegung hat bei der Hinterlegungsstelle des Leistungsorts zu erfolgen." [requiredPlace]
    (d.valid requiredPlace),
   finding "performance-place-office-used" d
    "Tatsächlich wurde die rechtlich einschlägige Hinterlegungsstelle des Leistungsorts verwendet." [requiredPlace]
    (.all [d.valid requiredPlace,named,f.matchesPlace]) (some d.submission.reachedOffice.atTime),
   finding "damages-for-other-deposit-office" d
    "Der Schuldner muss den konkret aus der Hinterlegung bei einer anderen Stelle entstandenen Schaden ersetzen."
    [wrongPlaceDamage,requiredPlace] (.all [d.valid wrongPlaceDamage,named,.deny f.matchesPlace,
      .fact "Konkreter Schadensposten ist durch die andere Hinterlegungsstelle verursacht" f.specificDamageBecauseOfOtherOffice
        [wrongPlaceDamage]])]

structure Notice where
  deposit : String
  key : CreditorDefault.Performance
  recipient : String
  delivered : Occurrence
  recipientRepresentsThisCreditor : Evidence := .unknown
  legallyEffectiveDepositNotice : Evidence := .unknown
  withoutCulpableDelay : Evidence := .unknown
  deriving Repr

structure NoticeAssessment where
  context : Facts
  impracticableInScope : Evidence := .unknown
  notice : Record Notice := {}
  damageCausedByOmission : Evidence := .unknown
  deriving Repr

def NoticeAssessment.receivedInTime (m : NoticeAssessment) : Guard :=
  let d := m.context
  m.notice.guard "Einschlägige unverzügliche Hinterlegungsanzeige" [notificationDuty] fun n =>
    .all [.check "Anzeige betrifft dieselbe Hinterlegung, dieselbe Schuld und einen bezeichneten Empfänger"
        (n.deposit == d.submission.deposit && n.key == d.matter.key && !n.recipient.isEmpty &&
          d.submission.reachedOffice.atTime ≤ n.delivered.atTime),
      n.delivered.observed d.matter.asOf "Tatsächliche Anzeige beim Gläubiger" [notificationDuty],
      .fact "Empfänger ist rechtlich maßgeblich für diese Gläubigerposition" n.recipientRepresentsThisCreditor [notificationDuty],
      .fact "Inhalt ist eine rechtlich wirksame Hinterlegungsanzeige" n.legallyEffectiveDepositNotice [notificationDuty],
      .fact "Anzeige ist ohne schuldhaftes Zögern erfolgt" n.withoutCulpableDelay [notificationDuty]]

def NoticeAssessment.rules (m : NoticeAssessment) : List (Branch String) :=
  let d := m.context
  let exception := Guard.fact "Hinterlegungsanzeige ist im konkreten Fall untunlich" m.impracticableInScope [notificationException]
  let duty := Guard.all [d.valid notificationDuty,.deny exception]
  [finding "notify-without-culpable-delay" d "Der Schuldner muss die Hinterlegung unverzüglich dem Gläubiger anzeigen."
    [notificationDuty,notificationException] duty,
   finding "may-omit-impracticable-notice" d "Die konkret untunliche Anzeige darf unterbleiben."
    [notificationException] (.all [d.valid notificationException,exception]),
   finding "notification-damage-after-omission" d
    "Für den aus der pflichtwidrig unterlassenen Anzeige entstandenen konkreten Schaden besteht eine Ersatzpflicht."
    [notificationDamages,notificationDuty,notificationException] (.all [duty,.deny m.receivedInTime,
      .fact "Der bezeichnete Schadensposten ist auf genau diese Unterlassung zurückzuführen" m.damageCausedByOmission [notificationDamages]])]

inductive DeliveryRoute where
  | direct (legallyNoPostalDispatch : Evidence)
  | postal (deposit object office : String) (posted : Occurrence) (sameArticleLegallySent : Evidence)
  | unknown | disputed
  deriving Repr

def DeliveryRoute.postedBeforeReceipt (r : DeliveryRoute) (d : Facts) : Guard := match r with
  | .postal deposit object office posted legallySent => .all [
      .check "Aufgabe zur Post und Empfang betreffen genau diese Sache bei derselben Hinterlegungsstelle"
        (deposit == d.submission.deposit && object == d.submission.object && office == d.submission.publicOffice),
      posted.observed d.matter.asOf "Die später tatsächlich hinterlegte Sache wurde zur Post aufgegeben" [postalEffect],
      .check "Aufgabe liegt zwischen Entstehung der Verpflichtung und tatsächlicher Ankunft bei der Hinterlegungsstelle"
        (d.matter.created.atTime ≤ posted.atTime && posted.atTime ≤ d.submission.reachedOffice.atTime),
      .fact "Die konkret hinterlegte Sache wurde auf diesem Postweg an diese Stelle gesandt" legallySent [postalEffect]]
  | .direct known => .fact "Die hinterlegte Sache wurde mit der Post übersandt" (absentEvidence known) [postalEffect]
  | .unknown => .fact "Übersendung der hinterlegten Sache durch die Post ist offen" .unknown [postalEffect]
  | .disputed => .fact "Übersendung durch die Post ist streitig" .disputed [postalEffect]

def DeliveryRoute.legalStart (r : DeliveryRoute) (d : Facts) : Option Tick := match r with
  | .direct .yes => some d.submission.reachedOffice.atTime
  | .postal _ _ _ posted _ => if (r.postedBeforeReceipt d).established then some posted.atTime else none
  | _ => none

def DeliveryRoute.rule (r : DeliveryRoute) (d : Facts) : Branch String :=
  finding "legal-effects-date-back-to-qualifying-posting" d
    "Die Wirkung der tatsächlich erfolgten Hinterlegung reicht auf die Aufgabe genau dieser Sache zur Post zurück."
    [postalEffect] (.all [d.valid postalEffect,r.postedBeforeReceipt d]) (r.legalStart d)

inductive ClosureKind where
  | byDebtorWaiver (actor : String)
  | byCreditorAcceptance (actor : String) (holdsCreditorPosition : Evidence)
  | byFinalJudgment (caseId creditor debtor : String) (betweenThesePartiesAndFinal : Evidence)
      (declaresThisDepositLawful : Evidence)
  deriving Repr

structure ClosureAct where
  id : String
  deposit : String
  office : String
  kind : ClosureKind
  appeared : Occurrence
  actEffectiveTowardThisOffice : Evidence := .unknown
  depositSubsistedAtClosure : Evidence := .unknown
  afterSubmissionAtSharedTick : Evidence := .unknown
  deriving Repr

def ClosureKind.source : ClosureKind → String
  | .byDebtorWaiver _ => waiver
  | .byCreditorAcceptance .. => acceptance
  | .byFinalJudgment .. => judgment

def ClosureAct.applies (e : ClosureAct) (f : Facts) : Guard :=
  let src := e.kind.source
  let d := f.submission
  let c := f.matter
  .all [.check "Ausschlussvorgang wird bei derselben Hinterlegungsstelle für dieselbe Hinterlegung geltend gemacht"
      (!e.id.isEmpty && e.deposit == d.deposit && e.office == d.publicOffice),
    e.appeared.observed c.asOf "Wirksame Erklärung oder Vorlage bei der Hinterlegungsstelle" [src],
    if e.appeared.atTime == d.reachedOffice.atTime then
      .fact "Bei gleicher Zeitmarke ist geklärt, dass der Ausschluss an diese Hinterlegung anschließt"
        e.afterSubmissionAtSharedTick [src]
    else .check "Ausschlussvorgang folgt auf die Hinterlegung" (d.reachedOffice.atTime < e.appeared.atTime),
    .fact "Der konkrete Vorgang ist gegenüber der Hinterlegungsstelle rechtlich belegt"
      e.actEffectiveTowardThisOffice [src],
    .fact "Gerade diese Hinterlegung bestand beim Ausschluss noch fort" e.depositSubsistedAtClosure [src],
    match e.kind with
    | .byDebtorWaiver actor => .check "Rechtsinhaber erklärt den Rücknahmeverzicht" (actor == c.key.debtor)
    | .byCreditorAcceptance actor represented => .all [.check "Erklärender Gläubiger ist bezeichnet" !actor.isEmpty,
        .fact "Erklärende Person ist zugunsten genau dieser Gläubigerposition berechtigt" represented [src]]
    | .byFinalJudgment file creditor debtor parties judgement => .all [
        .check "Urteil ist einem bezeichneten Verfahren, dem Schuldner und einer Gläubigerperson zugeordnet"
          (!file.isEmpty && debtor == c.key.debtor && !creditor.isEmpty),
        .fact "Urteil zwischen den rechtlich maßgeblichen Parteien ist rechtskräftig" parties [src],
        .fact "Urteil erklärt genau diese Hinterlegung für rechtmäßig" judgement [src]]]

inductive InsolvencyStatus where
  | closedOrNeverApplies (legallyNoCurrentInsolvency : Evidence)
  | active (debtor proceeding : String) (opening : Occurrence) (continuesAtReview : Evidence)
  | unknown | disputed
  deriving Repr

structure WithdrawalAssessment where
  context : Facts
  closures : List ClosureAct := []
  closureRecordComplete : Evidence := .unknown
  sameDepositStillHeld : Evidence := .unknown
  receiptRoute : DeliveryRoute := .unknown
  insolvency : InsolvencyStatus := .unknown
  deriving Repr

def WithdrawalAssessment.closureCondition (r : WithdrawalAssessment) (a : ClosureAct) : Guard :=
  if (r.closures.filter (·.id == a.id)).length > 1 then
    .fact "Mehrfache Belege derselben Ausschlusskennung sind abzugleichen" .disputed [a.kind.source]
  else a.applies r.context

def WithdrawalAssessment.lock (r : WithdrawalAssessment) : Guard := .any (
  r.closures.map (r.closureCondition ·) ++
  [.fact "Ein weiterer gesetzlicher Rücknahmeausschluss kommt in Betracht"
    (absentEvidence r.closureRecordComplete) [returnRight]])

def WithdrawalAssessment.outstanding (r : WithdrawalAssessment) (src : String) : Guard :=
  .all [r.context.valid src,
    .fact "Genau diese Hinterlegung liegt weiterhin vor und wurde vorher nicht zurückgenommen" r.sameDepositStillHeld [src],
    .deny r.lock]

def WithdrawalAssessment.insolvent (r : WithdrawalAssessment) : Guard :=
  let src := insolvencyRestriction
  let f := r.context
  match r.insolvency with
  | .closedOrNeverApplies checked => .fact "Das Insolvenzverfahren über den Schuldner läuft beim Bewertungszeitpunkt"
      (absentEvidence checked) [src]
  | .active debtor proceeding opening continued =>
    if debtor != f.matter.key.debtor || proceeding.isEmpty then
      .fact "Der Insolvenzbeleg betrifft dieses Schuldnervermögen und diesen Bezugszeitpunkt noch nicht"
        .unknown [src]
    else if opening.established == .yes && continued == .yes && f.matter.asOf < opening.atTime then
      .fact "Fortdauer im Bewertungszeitpunkt und eine spätere Eröffnung widersprechen sich" .disputed [src]
    else .all [opening.observed f.matter.asOf "Tatsächliche gerichtliche Eröffnung des Insolvenzverfahrens" [src],
        .fact "Das konkrete Insolvenzverfahren dauert im Bewertungszeitpunkt an" continued [src]]
  | .unknown => .fact "Fortdauer eines das Vermögen des Schuldners betreffenden Insolvenzverfahrens ist offen" .unknown [src]
  | .disputed => .fact "Insolvenzverfahren über das Vermögen des Schuldners ist streitig" .disputed [src]

def WithdrawalAssessment.canExercise (r : WithdrawalAssessment) : Guard :=
  .all [r.outstanding returnRight,.deny r.insolvent]

def WithdrawalAssessment.rules (r : WithdrawalAssessment) : List (Branch String) :=
  let d := r.context
  let reviewTime := some d.matter.asOf
  let right := r.outstanding returnRight
  let blocked := r.closures.map fun cl =>
    let src := cl.kind.source
    let reason := match cl.kind with
      | .byDebtorWaiver _ => "Verzicht des Schuldners gegenüber der Stelle"
      | .byCreditorAcceptance .. => "Annahmeerklärung des Gläubigers gegenüber der Stelle"
      | .byFinalJudgment .. => "Vorlage eines rechtskräftigen Urteils über die Rechtmäßigkeit dieser Hinterlegung"
    finding ("withdrawal-excluded-" ++ cl.id) d (s!"Dieser Vorgang erfüllt den Ausschlussgrund {reason}.") [src]
      (.all [d.valid src,r.closureCondition cl]) (some cl.appeared.atTime)
  let vested := Guard.all [d.valid discharge,r.lock]
  [finding "debtor-retains-withdrawal-right" d "Für die fortbestehende Hinterlegung steht das Rücknahmerecht dem Schuldner zu."
      [returnRight] right reviewTime,
   finding "debtor-may-exercise-existing-withdrawal-right" d "Der Schuldner kann das fortbestehende Rücknahmerecht im geprüften Zeitraum ausüben."
      [returnRight,insolvencyRestriction] r.canExercise reviewTime,
   finding "withdrawal-right-is-not-attachable" d "Das festgestellte Rücknahmerecht ist der Pfändung nicht unterworfen."
      [noAttachment,returnRight] (r.outstanding noAttachment) reviewTime,
   finding "debtor-may-not-exercise-withdrawal-during-insolvency" d
      "Der Schuldner kann das fortbestehende Rücknahmerecht während dieses Insolvenzverfahrens nicht ausüben."
      [insolvencyRestriction,returnRight] (.all [r.outstanding insolvencyRestriction,r.insolvent]) reviewTime,
   finding "deposit-discharges-debtor-on-final-withdrawal-exclusion" d
      "Der nachgewiesene Ausschluss der Rücknahme befreit von genau dieser Verbindlichkeit wie bei Leistung im Zeitpunkt der Hinterlegung."
      [discharge,waiver,acceptance,judgment,postalEffect] vested (r.receiptRoute.legalStart d)] ++ blocked

namespace Examples

open PerformanceBreach.Examples (recorded absentRecord occurred)

def key : CreditorDefault.Performance :=
  ⟨"Erfüllungsfall K","Leistungsanspruch P","hinterlegungsfähige Leistung","Adil","Gläubigerposition G"⟩
def matter : Case := ⟨key,occurred "Anspruch wirksam entstanden" 11,94,.yes,.yes⟩
def submission : Submission :=
  ⟨"Hinterlegung H9",key,"Bezeichnetes Wertpapier A",.securities,key.debtor,"Öffentliche Stelle O",
    occurred "Rechtlich einschlägige Hinterlegung erfolgt" 35,.yes,.yes,.yes⟩
def initial : DepositGrounds := ⟨35,key,.assessed .yes,.no,.no,.no,.no,.no⟩
def delayed : Facts := ⟨matter,submission,initial⟩
def defaultFacts : CreditorDefault.Facts := {
  key, time := 32, asOf := matter.asOf, obligationExamined := .yes
  actualOffer := recorded ⟨key,occurred "Gehöriges Angebot an den Gläubiger" 32,.yes⟩
  verbalOffer := absentRecord, priorRefusal := absentRecord
  cooperation := { actionNeededForThisPerformance := .no, timing := .notFixed, invoked := absentRecord }
  ability := some ⟨key,32,.yes⟩, acceptance := .notAccepted, tenderTime := .fixedTimeReached
  temporaryPrevention := .no, announced := absentRecord, ended := absentRecord }
def throughDefaultRules : Facts := { delayed with grounds := { initial with delay := .calculated defaultFacts } }
def personal : Facts := { delayed with grounds := { initial with
  delay := .assessed .no, otherCreditorPersonalObstacle := .yes, cannotPerformSafelyDueToThisObstacle := .yes } }
def uncertain : Facts := { delayed with grounds := { initial with
  delay := .assessed .no, creditorIdentityUncertain := .yes, uncertaintyIsNonnegligent := .yes,
  cannotPerformSafelyDueToUncertainty := .yes } }
def onlyPlanned : Facts := { delayed with submission := { submission with reachedOffice :=
  { submission.reachedOffice with established := .no } } }
def exchange : ExchangeCondition := ⟨delayed,"Übergabe Werkstück X",.yes,recorded (occurred "Empfang tatsächlich bedingt" 35),.yes⟩
def venue : VenueAssessment := ⟨delayed,.assessed "Lübeck" .yes,"Lübeck",.yes,.no⟩
def misdirected : VenueAssessment := { venue with officeLocation := "Dresden", specificDamageBecauseOfOtherOffice := .yes }
def notice : Notice := ⟨submission.deposit,key,"Empfangsberechtigte Dana",occurred "Gesonderte Anzeige empfangen" 37,.yes,.yes,.yes⟩
def absentNotice : NoticeAssessment := ⟨delayed,.no,absentRecord,.yes⟩
def postal : DeliveryRoute :=
  .postal submission.deposit submission.object submission.publicOffice (occurred "Wertpapier zur Post aufgegeben" 29) .yes
def waiverAct : ClosureAct := ⟨"Verzicht R",submission.deposit,submission.publicOffice,
  .byDebtorWaiver key.debtor,occurred "Wirksamer Verzicht bei der Stelle" 61,.yes,.yes,.unknown⟩
def acceptanceAct : ClosureAct := ⟨"Annahme A",submission.deposit,submission.publicOffice,
  .byCreditorAcceptance "Dana" .yes,occurred "Wirksame Annahme der Stelle erklärt" 68,.yes,.yes,.unknown⟩
def judgmentAct : ClosureAct := ⟨"Formelle Vorlage U",submission.deposit,submission.publicOffice,
  .byFinalJudgment "Gerichtsakte Y" "Dana" key.debtor .yes .yes,
  occurred "Rechtskräftiges Urteil bei der Stelle vorgelegt" 72,.yes,.yes,.unknown⟩
def movableStillHeld : WithdrawalAssessment := ⟨delayed,[],.yes,.yes,.direct .yes,.closedOrNeverApplies .yes⟩
def frozen : WithdrawalAssessment :=
  { movableStillHeld with insolvency := .active key.debtor "Insolvenzaktenzeichen I" (occurred "Insolvenz eröffnet" 75) .yes }
def foreignInsolvency : WithdrawalAssessment := {
  frozen with
  insolvency := .active "Andere Person" "Aktenzeichen O" (occurred "Fremde Insolvenzeröffnung" 72) .yes }
def closedDeposit : WithdrawalAssessment := { movableStillHeld with closures := [waiverAct], receiptRoute := postal }

private def get (findings : List (Branch String)) (name : String) : Option (Branch String) :=
  findings.find? (·.id == "performance-deposit-" ++ name)
private def status (findings : List (Branch String)) (name : String) (flag : Bool := true) : Bool :=
  ((get findings name).map (fun r => r.guard.established flag)).getD false
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

theorem depositGroundsAreAlternativeAndAuthorizationDoesNotEstablishExecution :
  status delayed.groundRules "deposit-in-acceptance-default" ∧
  status throughDefaultRules.groundRules "deposit-in-acceptance-default" ∧
  status personal.groundRules "deposit-with-personal-obstacle" ∧
  status uncertain.groundRules "deposit-with-nonnegligent-uncertainty" ∧
  status ({ uncertain with grounds := { uncertain.grounds with uncertaintyIsNonnegligent := .no } } :
    Facts).groundRules "deposit-with-nonnegligent-uncertainty" false ∧
  status onlyPlanned.groundRules "deposit-in-acceptance-default" ∧
  status onlyPlanned.groundRules "deposit-was-validly-made" false ∧
  status ({ delayed with submission := { submission with kind := .outside } } :
    Facts).groundRules "deposit-in-acceptance-default" false := by decide

theorem recipientConditionAndVenueAreNotExecutionOrAutomaticDamage :
  status ({ exchange with restriction := absentRecord } : ExchangeCondition).rules "may-condition-release-on-counterperformance" ∧
  status ({ exchange with restriction := absentRecord } : ExchangeCondition).rules "release-actually-condition-dependent" false ∧
  status exchange.rules "release-actually-condition-dependent" ∧
  status venue.rules "performance-place-office-used" ∧
  status misdirected.rules "damages-for-other-deposit-office" ∧
  status ({ misdirected with specificDamageBecauseOfOtherOffice := .no } : VenueAssessment).rules
    "damages-for-other-deposit-office" false ∧
  (misdirected.deposit.valid requiredPlace).established = true := by decide

theorem exactNoticeAndImpracticabilityControlLiability :
  status absentNotice.rules "notify-without-culpable-delay" ∧
  status absentNotice.rules "notification-damage-after-omission" ∧
  status ({ absentNotice with notice := recorded notice } : NoticeAssessment).rules "notification-damage-after-omission" false ∧
  status ({ absentNotice with impracticableInScope := .yes } : NoticeAssessment).rules "may-omit-impracticable-notice" ∧
  status ({ absentNotice with impracticableInScope := .yes } : NoticeAssessment).rules "notification-damage-after-omission" false ∧
  unresolved ({ absentNotice with notice := {} } : NoticeAssessment).receivedInTime := by decide

theorem postageRequiresActualSubmissionOfExactlyThisObject :
  (postal.rule delayed).eventAt = some 29 ∧
  (postal.rule onlyPlanned).guard.established false ∧
  ((DeliveryRoute.postal submission.deposit "anderes Wertpapier" submission.publicOffice
    (occurred "Andere Sendung" 29) .yes).rule delayed).guard.established false := by decide

theorem theThreeExclusionGroundsNeedAnEffectiveActForTheSameDeposit :
  closedDeposit.lock.established ∧
  ({ movableStillHeld with closures := [acceptanceAct] } : WithdrawalAssessment).lock.established ∧
  ({ movableStillHeld with closures := [judgmentAct] } : WithdrawalAssessment).lock.established ∧
  ({ movableStillHeld with closures := [{ judgmentAct with actEffectiveTowardThisOffice := .no }] } :
    WithdrawalAssessment).lock.established false ∧
  ({ movableStillHeld with closures := [{ waiverAct with appeared := occurred "Vor Hinterlegung" 34 }] } :
    WithdrawalAssessment).lock.established false ∧
  unresolved ({ movableStillHeld with closureRecordComplete := .unknown } : WithdrawalAssessment).lock := by decide

private def finalDischarge := "deposit-discharges-debtor-on-final-withdrawal-exclusion"
theorem insolvencyAloneLeavesTheRightAndHistoricalDischargeSurvivesRelease :
  status frozen.rules "debtor-retains-withdrawal-right" ∧
  status frozen.rules "withdrawal-right-is-not-attachable" ∧
  status frozen.rules "debtor-may-not-exercise-withdrawal-during-insolvency" ∧
  status frozen.rules finalDischarge false ∧
  unresolved foreignInsolvency.canExercise ∧
  ((get closedDeposit.rules finalDischarge).bind (·.eventAt)) = some 29 ∧
  status ({ closedDeposit with sameDepositStillHeld := .no } : WithdrawalAssessment).rules finalDischarge ∧
  status ({ closedDeposit with sameDepositStillHeld := .no } : WithdrawalAssessment).rules "debtor-retains-withdrawal-right" false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"performance-deposit-" ++ id,description,findings,some matter.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "creditor-delays" "Die bezeichnete Leistung wird während nachgewiesenen Annahmeverzugs wirksam bei der öffentlichen Stelle hinterlegt."
    delayed.groundRules,
  demo "calculated-creditor-delay" "Der Annahmeverzug folgt aus dem zugeordneten gehörigen Angebot bei t32, der Nichtannahme und dem später noch andauernden Annahmeverzug bei t35."
    throughDefaultRules.groundRules,
  demo "personal-obstacle" "Ein rechtlich erheblicher Grund in der Person des Gläubigers blockiert die gesicherte Leistung ohne Annahmeverzug."
    personal.groundRules,
  demo "uncertain-creditor" "Die Person des Berechtigten ist ohne Fahrlässigkeit des Schuldners ungewiss."
    uncertain.groundRules,
  demo "uncertain-care-open" "Ungewissheit steht fest. Ob sie auf Fahrlässigkeit beruht, bleibt offen."
    ({ uncertain with grounds := { uncertain.grounds with uncertaintyIsNonnegligent := .unknown } } : Facts).groundRules,
  demo "not-yet-deposited" "Verzug und geeigneter Gegenstand sind festgestellt. Die geplante Hinterlegung ist noch nicht erfolgt."
    onlyPlanned.groundRules,
  demo "exchange-condition" "Leistung ist nur gegen den bezeichneten Gegenstand geschuldet. Die Empfangsbeschränkung bei der Hinterlegungsstelle ist belegt."
    exchange.rules,
  demo "only-authorized-to-condition" "Der Schuldner darf den Empfang von einer Gegenleistung abhängig machen. Einen solchen Vorgang weist die vollständig geprüfte Akte nicht aus."
    ({ exchange with restriction := absentRecord } : ExchangeCondition).rules,
  demo "correct-venue" "Die öffentliche Hinterlegungsstelle liegt am für diese Schuld geprüften Leistungsort."
    venue.rules,
  demo "wrong-venue-damage" "Ein bezifferter Schaden ist nachweislich aus der Hinterlegung bei einer anderen öffentlichen Stelle entstanden."
    misdirected.rules,
  demo "late-notice-damage" "Die unverzüglich geschuldete Anzeige ist ausgeblieben. Gerade daraus ist ein belegter Schaden entstanden."
    absentNotice.rules,
  demo "notice-is-impracticable" "Für genau diesen Vorgang wurde geprüft, dass die Anzeige untunlich ist."
    ({ absentNotice with impracticableInScope := .yes } : NoticeAssessment).rules,
  demo "notice-document-open" "Die verfügbare Akte klärt weder eine rechtzeitige Anzeige noch ihr Ausbleiben."
    ({ absentNotice with notice := {} } : NoticeAssessment).rules,
  demo "post-deposit" "Die Hinterlegung erfolgt bei t35. Die identische Sache war bei t29 zur Post aufgegeben worden."
    [postal.rule delayed],
  demo "post-awaiting-arrival" "Die Postaufgabe ist belegt. Bei der öffentlichen Stelle ist die Hinterlegung nachweislich noch nicht erfolgt."
    [postal.rule onlyPlanned],
  demo "withdrawal-still-open" "Rechtserhebliche Ausschlussakte sind nach vollständiger Prüfung ausgeblieben."
    movableStillHeld.rules,
  demo "waiver-and-discharge" "Der Schuldner verzichtet nach der postalisch bewirkten Hinterlegung wirksam auf sein Rücknahmerecht."
    closedDeposit.rules,
  demo "creditor-accepts" "Die rechtlich berechtigte Person erklärt der Hinterlegungsstelle die Annahme."
    ({ movableStillHeld with closures := [acceptanceAct] } : WithdrawalAssessment).rules,
  demo "judgment-supplied" "Die Stelle erhält das rechtskräftige Urteil zwischen den Parteien über genau diese Hinterlegung."
    ({ movableStillHeld with closures := [judgmentAct] } : WithdrawalAssessment).rules,
  demo "in-insolvency" "Ein Insolvenzverfahren über den Schuldner läuft. Die Akte belegt keinen sonstigen Ausschluss des Rücknahmerechts."
    frozen.rules,
  demo "released-after-exclusion" "Die Rücknahme war wirksam ausgeschlossen, bevor die Stelle die Sache dem Berechtigten auszahlte."
    ({ closedDeposit with sameDepositStillHeld := .no } : WithdrawalAssessment).rules]

end Examples

def package : Package := ⟨"performance-deposit",
  "Hinterlegung, Rücknahme und Erfüllungswirkung (§§ 372–378 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.PerformanceDeposit
