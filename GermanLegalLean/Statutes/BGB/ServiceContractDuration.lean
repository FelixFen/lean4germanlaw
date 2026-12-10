import GermanLegalLean.Statutes.BGB.ServiceContracts
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.DigitalProductChanges

namespace GermanLegalLean.BGB.ServiceContractDuration

open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceAgreement ServiceRef)
open LeaseNoticeEvidence (Access)

abbrev endSource := "bgb.620.1.1.expiry-of-the-determined-service-term"
abbrev ordinarySource := "bgb.620.2.1.ordinary-termination-of-indefinite-service"
abbrev fixedEmploymentSource := "bgb.620.3.1.fixed-term-employment-subject-to-tzbfg"
abbrev digitalSource := "bgb.620.4.1.ending-a-consumer-contract-for-digital-services"
abbrev longSource := "bgb.624.1.service-provider-may-terminate-after-five-years"
abbrev sixMonthsSource := "bgb.624.2.six-months-notice"
abbrev extensionSource := "bgb.625.1.indefinite-continuation-known-to-other-party"

def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
def gap (source label : String) : Guard := fact source label .unknown

def earlier (x y : Moment) : Bool := x.noLaterThan y && !y.noLaterThan x

def dates (first second : Observation) (test : Moment → Moment → Bool)
    (source label : String) : Guard :=
  match first,second with
  | .occurred x,.occurred y => .check label (test x y)
  | .disputed,_ | _,.disputed => fact source label .disputed
  | .absent,_ | _,.absent => .bottom
  | _,_ => gap source label

inductive RelationshipKind where
  | employment (established : Evidence)
  | otherService (established : Evidence)
  | unknown | disputed
  deriving Repr

def RelationshipKind.isEmployment (k : RelationshipKind) (source : String) : Guard :=
  match k with
  | .employment e => fact source "Ein Arbeitsverhältnis ist für den bezeichneten Vertrag festgestellt" e
  | .otherService .yes => .bottom
  | .disputed | .otherService .disputed => fact source "Einordnung als Arbeits- oder anderes Dienstverhältnis ist streitig" .disputed
  | _ => gap source "Einordnung des konkreten Rechtsverhältnisses als Arbeitsvertrag"

structure Review where
  agreement : ServiceAgreement
  kind : RelationshipKind := .unknown
  deriving Repr

def Review.employment (r : Review) (source : String) : Guard :=
  .all [r.agreement.scope source,r.kind.isEmployment source]

def Review.otherService (r : Review) (source : String) : Guard := .all [r.agreement.scope source,
  match r.kind with
  | .otherService e => fact source "Für diesen Vorgang gilt das Recht des sonstigen Dienstverhältnisses" e
  | .employment .yes => .bottom
  | .disputed | .employment .disputed => fact source "Einordnung als Arbeits- oder anderes Dienstverhältnis ist streitig" .disputed
  | _ => gap source "Rechtliche Qualifikation als sonstiges Dienstverhältnis"]

inductive EndBasis where
  | agreedTime | natureOrPurpose | unknown | disputed
  deriving Repr

structure FixedEnd where
  ref : ServiceRef
  basis : EndBasis
  definedForThisAgreement : Evidence := .unknown
  firstAfterTerm : Moment
  deriving Repr

def FixedEnd.qualified (e : FixedEnd) (r : Review) (source : String) : Guard :=
  r.agreement.inCase e.ref source (.all [
    fact source "Der konkrete Dienstvertrag ist auf die rechtlich bestimmte Zeit eingegangen" e.definedForThisAgreement,
    dates r.agreement.concluded (.occurred e.firstAfterTerm) earlier source
      "Die ausschließliche Zeitgrenze liegt nach Vertragsabschluss",
    match e.basis with
    | .agreedTime | .natureOrPurpose => .top
    | .unknown => gap source "Bestimmung der Dauer durch Vertrag, Beschaffenheit oder Zweck der Dienste"
    | .disputed => fact source "Bestimmung der Dauer ist streitig" .disputed])

inductive Duration where
  | defined (definition : FixedEnd)
  | indefinite (noTermSetByAgreement : Evidence) (noTermFromNature : Evidence) (noTermFromPurpose : Evidence)
  | unknown | disputed
  deriving Repr

def Duration.indefiniteGuard (d : Duration) (r : Review) : Guard :=
  .all [r.agreement.scope ordinarySource,
    match d with
    | .indefinite agreed nature purpose => .all [
        fact ordinarySource "Keine Dauer vereinbart" agreed,
        fact ordinarySource "Aus der Beschaffenheit der bezeichneten Dienste folgt keine bestimmte Dauer" nature,
        fact ordinarySource "Aus dem Zweck der bezeichneten Dienste folgt keine bestimmte Dauer" purpose]
    | .defined e => if (e.qualified r ordinarySource).established then .bottom
      else gap ordinarySource "Die eingetragene Dauer ist diesem Vertrag rechtlich zugeordnet"
    | .unknown => gap ordinarySource "Ob eine zeitliche Befristung rechtlich bestimmt ist"
    | .disputed => fact ordinarySource "Die bestimmte oder fehlende Dauer des Dienstverhältnisses ist streitig" .disputed]

def Duration.fixedEmploymentRegime (d : Duration) (r : Review) : Guard := .all [r.employment fixedEmploymentSource,
  match d with
  | .defined e => e.qualified r fixedEmploymentSource
  | .indefinite _ _ _ => .deny (d.indefiniteGuard r)
  | .unknown => gap fixedEmploymentSource "Arbeitsvertrag ist zeitlich oder zweckbezogen auf bestimmte Zeit eingegangen"
  | .disputed => fact fixedEmploymentSource "Ob eine Befristung des Arbeitsvertrags vereinbart ist, ist streitig" .disputed]

def FixedEnd.ordinaryExpiry (e : FixedEnd) (r : Review) : Guard := .all [r.otherService endSource,
  e.qualified r endSource,
  .check "Die bestimmte Dienstzeit ist zum Prüfzeitpunkt abgelaufen" (e.firstAfterTerm.noLaterThan r.agreement.asOf)]

structure FixedEmploymentExpiry where
  fixedTerm : FixedEnd
  firstAfterLegalEnd : Moment
  validFixedTermUnderApplicableLaw : Evidence := .unknown
  endedAtThisTimeUnderPartTimeAndFixedTermAct : Evidence := .unknown
  deriving Repr

def FixedEmploymentExpiry.occurred (f : FixedEmploymentExpiry) (r : Review) : Guard := .all [
  (Duration.defined f.fixedTerm).fixedEmploymentRegime r,
  fact fixedEmploymentSource "Wirksamkeit der Befristung nach dem TzBfG ist für genau diesen Vertrag festgestellt"
    f.validFixedTermUnderApplicableLaw,
  (match f.fixedTerm.basis with
   | .agreedTime => .check "Bei kalendermäßiger Befristung endet der Arbeitsvertrag an der vereinbarten Zeitgrenze"
       (f.fixedTerm.firstAfterTerm.noLaterThan f.firstAfterLegalEnd &&
         f.firstAfterLegalEnd.noLaterThan f.fixedTerm.firstAfterTerm)
   | .natureOrPurpose => .check "Bei Zweckbefristung liegt das Ende frühestens am Eintritt des festgestellten Zwecks"
       (f.fixedTerm.firstAfterTerm.noLaterThan f.firstAfterLegalEnd)
   | .unknown => gap fixedEmploymentSource "Kalendermäßige oder zweckbezogene Befristung"
   | .disputed => fact fixedEmploymentSource "Die Befristungsart ist streitig" .disputed),
  fact fixedEmploymentSource "Die spezialgesetzlichen Bedingungen für dieses bestimmte Ende sind erfüllt"
    f.endedAtThisTimeUnderPartTimeAndFixedTermAct,
  .check "Der Zeitpunkt nach Eintritt des nach Spezialrecht ermittelten Endes ist erreicht"
    (f.firstAfterLegalEnd.noLaterThan r.agreement.asOf)]

inductive DigitalGround where
  | nonProvision (f : DigitalProductScope.Facts)
  | defect (f : DigitalProductDefectRemedies.Facts)
  | change (f : DigitalProductChanges.ChangeFacts)
  deriving Repr

def DigitalGround.context : DigitalGround → DigitalProductScope.Context
  | .nonProvision f => f.context
  | .defect f => f.ctx.quality.context
  | .change f => f.quality.context

def DigitalGround.legalRightAt (route : DigitalGround) (time : Tick) : Guard :=
  match route with
  | .nonProvision f => f.terminationRightAt time
  | .defect f => f.terminationRightAt time
  | .change f => f.exitRightAt time

structure DigitalEndingReview where
  ref : ServiceRef
  route : DigitalGround
  exactlyThisConsumerDigitalServiceContract : Evidence := .unknown
  relevantExtentCovered : Evidence := .unknown
  deriving Repr

def DigitalEndingReview.scope (d : DigitalEndingReview) (r : Review) : Guard :=
  let ctx := d.route.context
  r.agreement.inCase d.ref digitalSource (.all [
    .check "Digitaldienst, Rechtsgeschäft, Verbraucher und Unternehmer sind für dieselbe Rechtsfrage bezeichnet"
      (ctx.contract.id == d.ref.agreement && ctx.contract.business == d.ref.provider &&
        ctx.contract.customer == d.ref.recipient && ctx.product.id == d.ref.service),
    ctx.product.kind.digitalService,
    fact digitalSource "Geprüft wird der bezeichnete Verbrauchervertrag über diese digitale Dienstleistung"
      d.exactlyThisConsumerDigitalServiceContract,
    fact digitalSource "Der über die Verbrauchervorschrift ermittelte Beendigungsumfang erfasst genau den geprüften Digitaldienstvertrag"
      d.relevantExtentCovered])

def DigitalEndingReview.right (d : DigitalEndingReview) (r : Review) : Guard := .all [d.scope r,
  match r.agreement.asOf.tick?,r.agreement.concluded.when?.bind Moment.tick? with
  | some now,some agreed =>
    if now == d.route.context.asOf && agreed == d.route.context.contract.atTime then d.route.legalRightAt now
    else gap digitalSource "Vertragsschluss und Bewertungszeitpunkt stimmen im Digitaldienst und in der Fallakte überein"
  | _,_ => gap digitalSource "Vertrags- und Bewertungszeitpunkt der Digitaldienstleistung"]

inductive ExitForm where
  | termination | mutualAgreement
  deriving Repr, BEq

structure Notice where
  ref : ServiceRef
  id : String
  sender : String
  recipient : String
  issued : Observation
  access : Option Access := none
  form : ExitForm
  documents : Form.Facts := {}
  actuallyExpressesThisTerminationOrAgreement : Evidence := .unknown
  deriving Repr

private def accessStamp (a : Access) (n : Notice) : Option Stamp :=
  match a with
  | .fromReceipt file => file.toStamp? n.id n.recipient
  | .assessed file =>
    if file.declaration == n.id && file.addressee == n.recipient then some file.stamp else none

def Notice.bound (n : Notice) (r : Review) (source : String) : Guard :=
  let parties := (n.sender == n.ref.provider && n.recipient == n.ref.recipient) ||
    (n.sender == n.ref.recipient && n.recipient == n.ref.provider)
  r.agreement.inCase n.ref source (.all [
    .check "Erklärung und beide Vertragspartner in ihren Rollen sind eindeutig bestimmt" (!n.id.isEmpty && parties),
    n.issued.seen r.agreement.asOf "Die einschlägige Willenserklärung ist abgegeben" [source],
    dates r.agreement.concluded n.issued Moment.noLaterThan source "Erklärung folgt dem konkreten Vertragsschluss",
    fact source "Inhalt der Erklärung ist eine rechtlich entsprechende Kündigung oder Vereinbarung"
      n.actuallyExpressesThisTerminationOrAgreement])

def Notice.accessed (n : Notice) (r : Review) (source : String) : Guard × Option Tick :=
  match r.agreement.asOf.tick?,n.issued.when?.bind Moment.tick? with
  | some now,some issued =>
    let (guard,actual) := Access.recorded n.access n.id n.recipient now source
    let identity := match n.access.bind (fun a => accessStamp a n) with
      | some stamp =>
        if stamp.madeAt == issued then .top
        else fact source "Abgabe des bezeichneten Dokuments ist in Erklärung und Zugangsakte widersprüchlich datiert" .disputed
      | none => gap source "Zugangsbeleg enthält keine zugeordnete Abgabezeit"
    let combined := Guard.all [n.bound r source,guard,identity]
    (combined,if combined.established then actual else none)
  | _,_ => (gap source "Zeitliche Zuordnung des Zugangs und der Abgabe dieser Erklärung",none)

def Notice.ordinaryAvailability (n : Notice) (r : Review) (d : Duration) : Guard :=
  .all [d.indefiniteGuard r,n.bound r ordinarySource,
    .check "Geprüft wird die Kündigung durch einen der beiden Teile" (n.form == .termination)]


inductive LongCommitment where
  | forLifetime (whoseLife : String) (thatLifeLegallyDeterminesTheContract : Evidence)
  | fixedEnd (endAt : Moment) (durationLegallyDetermined : Evidence)
  | unknown | disputed
  deriving Repr

structure FiveYearReview where
  ref : ServiceRef
  start : Moment
  computation : Deadlines.StartBasis
  legallyDeterminedStart : Evidence := .unknown
  commitment : LongCommitment
  section624AppliesToTheContract : Evidence := .unknown
  relationshipContinuesAtReceipt : Evidence := .unknown
  deriving Repr

def FiveYearReview.limit (x : FiveYearReview) : Option Moment := do
  if x.legallyDeterminedStart != .yes || (x.computation == .dayStart && x.start.second.val != 0) then none
  else
    let endOfFive ← (Deadlines.periodEnd x.start.day x.computation (.years 5)).toOption
    return ⟨endOfFive.lastDay.addDays 1,0⟩

def LongCommitment.qualifies (x : LongCommitment) (limit receipt : Moment) : Guard :=
  match x with
  | .forLifetime person applies => .all [
      .check "Die Person, deren Lebenszeit die vereinbarte Dienstzeit bestimmt, ist bezeichnet" !person.isEmpty,
      fact longSource "Der Dienstvertrag ist rechtlich für genau diese Lebenszeit eingegangen" applies]
  | .fixedEnd ending verified => .all [
      fact longSource "Das vereinbarte feste Ende dieses Dienstverhältnisses ist wirksam festgelegt" verified,
      .check "Die vereinbarte feste Zeit reicht über fünf Jahre hinaus" (earlier limit ending),
      .check "Bei Kündigungszugang läuft die fest vereinbarte Dienstzeit noch" (earlier receipt ending)]
  | .unknown => gap longSource "Vertrag für eine Lebenszeit oder eine Dauer von mehr als fünf Jahren"
  | .disputed => fact longSource "Maßgebliche Dauer des Dienstvertrags ist streitig" .disputed

def FiveYearReview.afterFiveYears (x : FiveYearReview) (r : Review) (n : Notice) (received : Moment) : Guard :=
  let (access,tick) := n.accessed r longSource
  r.agreement.inCase x.ref longSource (.all [access,
    fact longSource "§ 624 ist für den bezeichneten Dienstvertrag einschlägig" x.section624AppliesToTheContract,
    fact longSource "Das zu kündigende Dienstverhältnis besteht im Zeitpunkt des konkreten Zugangs noch"
      x.relationshipContinuesAtReceipt,
    .check "Die dienstverpflichtete Partei kündigt" (n.sender == r.agreement.ref.provider && n.form == .termination),
    dates r.agreement.concluded (.occurred x.start) Moment.noLaterThan longSource
      "Das fünfjährige Dienstverhältnis wird ab seinem rechtlich bestimmten Beginn geprüft",
    (match tick,received.tick? with
     | some a,some b =>
       if a == b then .top else fact longSource "Zwischen Zugang und §-624-Kalenderakte bestehen widersprüchliche Zeiten" .disputed
     | _,_ => gap longSource "Rechtlich maßgeblicher Zugang dieser Kündigung"),
    match x.limit with
    | some limit => .all [x.commitment.qualifies limit received,
        .check "Die Kündigung ist nach Ablauf der Fünfjahreszeit zugegangen" (limit.noLaterThan received)]
    | none => gap longSource "Kalenderrechtlich berechnete Grenze nach Ablauf der fünf Jahre"])

def FiveYearReview.permitsEnd (x : FiveYearReview) (r : Review) (n : Notice) (received : Moment)
    (firstAfter : Moment) : Guard := .all [x.afterFiveYears r n received,
  .check "Geprüft wird das Ende nach Ablauf eines Kalendertags" (firstAfter.second.val == 0),
  match Deadlines.periodEnd received.day .event (.months 6) with
  | .ok result =>
    .check s!"Erste Zeit nach Ende ist frühestens nach dem {Deadlines.dateText result.lastDay}"
      ((compare result.lastDay firstAfter.day).isLT)
  | .error _ => gap sixMonthsSource "Kalenderrechtlicher Ablauf der Sechsmonatsfrist"]

structure ContinuationFacts where
  ref : ServiceRef
  firstAfterOriginalTime : Moment
  priorTimeReallyElapsedForThisAgreement : Evidence := .unknown
  continuedAt : Observation
  continuationIsTheSamePromisedService : Evidence := .unknown
  otherParty : String
  knewAt : Observation
  knewThisContinuationOfTheSameService : Evidence := .unknown
  section625Applies : Evidence := .unknown
  deriving Repr

def ContinuationFacts.scope (c : ContinuationFacts) (r : Review) : Guard :=
  let a := r.agreement
  a.inCase c.ref extensionSource (.all [
    fact extensionSource "Die ursprünglich bestimmte Dienstzeit ist im konkret geprüften Vertrag rechtlich abgelaufen"
      c.priorTimeReallyElapsedForThisAgreement,
    .check "Die Kenntnis betrifft die dienstberechtigte andere Partei" (c.otherParty == c.ref.recipient),
    dates a.concluded (.occurred c.firstAfterOriginalTime) earlier extensionSource "Ursprüngliche Dienstzeit liegt nach Vertragsschluss",
    c.continuedAt.seen a.asOf "Die dienstverpflichtete Partei setzte den Dienst tatsächlich fort" [extensionSource],
    c.knewAt.seen a.asOf "Der Dienstberechtigte hatte Kenntnis von der konkreten Fortsetzung" [extensionSource],
    dates (.occurred c.firstAfterOriginalTime) c.continuedAt Moment.noLaterThan extensionSource
      "Die betreffenden Tätigkeiten erfolgten nach Ablauf der ursprünglichen Dienstzeit",
    dates c.knewAt c.continuedAt Moment.noLaterThan extensionSource
      "Die andere Partei wusste von der konkret geprüften Weiterarbeit",
    fact extensionSource "Dieselben versprochenen Dienste werden im bezeichneten Verhältnis rechtlich fortgesetzt"
      c.continuationIsTheSamePromisedService,
    fact extensionSource "Die gesetzliche Verlängerungsregel gilt für das konkret geprüfte Verhältnis"
      c.section625Applies])

structure ContinuationProtest where
  service : ServiceRef
  sender : String
  recipient : String
  reached : Observation
  concernedOriginalTimeEndingAt : Moment
  opposesThisActualContinuation : Evidence := .unknown
  legallyPromptAndEffective : Evidence := .unknown
  deriving Repr

def ContinuationProtest.applies (p : ContinuationProtest) (c : ContinuationFacts) (r : Review) : Guard :=
  if p.service != c.ref || p.sender != c.ref.recipient || p.recipient != c.ref.provider ||
      !(p.concernedOriginalTimeEndingAt.noLaterThan c.firstAfterOriginalTime &&
        c.firstAfterOriginalTime.noLaterThan p.concernedOriginalTimeEndingAt) then
    gap extensionSource "Widerspruch bezieht sich auf denselben Vertrag und die konkrete Fortsetzung"
  else .all [p.reached.seen r.agreement.asOf "Konkreter Widerspruch ist zugegangen" [extensionSource],
    fact extensionSource "Der Widerspruch richtet sich gegen eben diese Fortsetzung" p.opposesThisActualContinuation,
    fact extensionSource "Zeit und Erklärung genügen den Anforderungen an den unverzüglichen wirksamen Widerspruch"
      p.legallyPromptAndEffective]

inductive ProtestReview where
  | recorded (p : ContinuationProtest) (onlyPotentiallyEffectiveProtest : Evidence)
  | noneAfterFullReview (completenessOfHistory : Evidence)
  | unknown | disputed
  deriving Repr

def ProtestReview.established (p : ProtestReview) (c : ContinuationFacts) (r : Review) : Guard :=
  match p with
  | .recorded warning complete =>
    let evidence := warning.applies c r
    if evidence.established then evidence else
      if complete == .yes then evidence
      else .any [evidence,fact extensionSource "Weitere möglicherweise rechtserhebliche Widersprüche"
        (if complete == .disputed then .disputed else .unknown)]
  | .noneAfterFullReview .yes => .bottom
  | .disputed | .noneAfterFullReview .disputed => fact extensionSource "Unverzüglicher Widerspruch ist streitig" .disputed
  | _ => gap extensionSource "Ob rechtzeitig gegen die konkrete Dienstfortsetzung widersprochen wurde"

def ContinuationFacts.indefinitelyContinues (c : ContinuationFacts) (r : Review) (p : ProtestReview) : Guard :=
  .all [c.scope r,.deny (p.established c r)]

end GermanLegalLean.BGB.ServiceContractDuration
