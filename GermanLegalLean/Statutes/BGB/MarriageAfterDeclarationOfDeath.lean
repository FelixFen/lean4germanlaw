import GermanLegalLean.Statutes.BGB.MarriageAnnulmentEffects
import GermanLegalLean.Statutes.BGB.MarriageAnnulmentProcedure

namespace GermanLegalLean.BGB.MarriageAfterDeclarationOfDeath

open MarriageImpediments (Case Key)
open MarriageAnnulmentExclusions (GroundReview)
open MarriageAnnulmentProcedure (Petition TimeFile RestoredCapacityWindow)
open MarriageAnnulmentEffects (FinalAnnulment)
open AvoidanceGrounds (Moment Observation)

abbrev bigamySource := "bgb.1319.1.1.annulment-for-prior-marriage-requires-both-to-know"
abbrev priorDissolutionSource := "bgb.1319.2.1.new-marriage-dissolves-earlier-marriage-unless-both-knew"
abbrev permanentSource := "bgb.1319.2.2.earlier-marriage-stays-dissolved-after-declaration-set-aside"
abbrev standingSource := "bgb.1320.1.1.remarrying-former-spouse-may-seek-annulment-unless-aware"
abbrev annualSource := "bgb.1320.1.2.annulment-request-within-one-year"
abbrev discoverySource := "bgb.1320.1.3.period-starts-upon-knowledge-of-continued-life"
abbrev protectionSource := "bgb.1320.1.4.corresponding-suspension-and-restored-capacity"
abbrev effectsSource := "bgb.1320.2.1.corresponding-effects-under-section-1318"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def gap (src label : String) : Guard := fact src label .unknown

private def emit (id subject outcome : String) (sources : List String) (test : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,test,if test.established then time else none⟩

private def sameTime (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def strictBefore (source label : String) (a b : Moment) : Guard :=
  if sameTime a b then gap source (label ++ ". Die Reihenfolge bei gleicher Zeitmarke ist ungeklärt")
  else .check label (a.noLaterThan b)

structure DeathDeclaration where
  priorMarriage : Key
  missing : String
  court : String
  docket : String
  order : String
  declared : Observation
  legallyEffective : Observation
  presumedDateOfDeath : Observation := .unknown
  effectiveDeclarationUnderApplicableLaw : Evidence := .unknown
  deriving Repr

structure Cancellation where
  declaration : String
  priorMarriage : Key
  missing : String
  order : String
  effective : Observation
  legalEffectForExactlyThisDeclaration : Evidence := .unknown
  deriving Repr

inductive CancellationHistory where
  | noneThroughWedding (complete : Evidence)
  | cancelled (entry : Cancellation)
  | unknown | disputed
  deriving Repr

structure Remarriage where
  current : Case
  wedding : Moment
  asOf : Moment
  earlier : Key
  remarrying : String
  declaration : DeathDeclaration
  cancellation : CancellationHistory
  currentMarriageLegallyConcluded : Evidence := .unknown
  earlierMarriageWouldHaveStillExistedApartFromTheDeclaration : Evidence := .unknown
  missingSpouseActuallyAliveAtNewWedding : Evidence := .unknown
  deriving Repr

def Remarriage.otherNewSpouse (m : Remarriage) : String :=
  if m.remarrying == m.current.key.first then m.current.key.second else m.current.key.first

def Cancellation.identified (a : Cancellation) (m : Remarriage) (src : String) : Guard :=
  if a.declaration == m.declaration.order && a.priorMarriage == m.earlier && a.missing == m.declaration.missing then .all [
    .check "Die Aufhebungsentscheidung ist eindeutig bezeichnet" (!a.order.isEmpty && a.order != a.declaration),
    fact src "Rechtswirkung dieser Aufhebung betrifft genau die vorgelegte Todeserklärung" a.legalEffectForExactlyThisDeclaration]
  else gap src "Die aufgehobene Todeserklärung gehört zu genau dieser früheren Ehe und zu dieser Person"

def Cancellation.bound (a : Cancellation) (m : Remarriage) (src : String) : Guard :=
  .all [a.identified m src,
    a.effective.seen m.asOf "Aufhebung der zugeordneten Todeserklärung ist bis zum Stichtag wirksam geworden" [src]]

def Remarriage.declarationStillOperativeWhenWedding (m : Remarriage) (src : String) : Guard :=
  match m.cancellation with
  | .noneThroughWedding .yes => .top
  | .noneThroughWedding .disputed | .disputed => fact src "Bestand der Todeserklärung bei der neuen Eheschließung ist streitig" .disputed
  | .noneThroughWedding _ | .unknown => gap src "Eine vorherige Aufhebung der Todeserklärung wurde geprüft"
  | .cancelled a => .all [a.identified m src,
    match a.effective with
    | .occurred when => strictBefore src "Der zugeordnete Aufhebungszeitpunkt liegt nach der neuen Eheschließung" m.wedding when
    | .disputed => fact src "Zeitliche Einordnung der Aufhebung der Todeserklärung ist streitig" .disputed
    | .absent | .unknown => gap src "Wirksamkeit der Aufhebung der Todeserklärung ist zeitlich eingeordnet"]

def Remarriage.bound (m : Remarriage) (src : String) : Guard :=
  let d := m.declaration
  let n := m.current
  .all [n.scope [src],
    .check "Beide Eheschließungen, die erneut heiratende Person und der frühere Ehegatte sind eindeutig zugeordnet"
      (m.wedding.tick? == some n.atTime && m.asOf.tick? == some n.asOf && !m.earlier.marriage.isEmpty &&
        m.earlier.marriage != n.key.marriage && d.priorMarriage == m.earlier &&
        n.key.contains m.remarrying && m.earlier.contains m.remarrying && m.earlier.contains d.missing &&
        !d.missing.isEmpty && !n.key.contains d.missing),
    .check "Gericht und Verfahren der Todeserklärung sind bestimmt" (!d.court.isEmpty && !d.docket.isEmpty && !d.order.isEmpty),
    d.declared.seen m.asOf "Das Gericht hat die bezeichnete Person für tot erklärt" [src],
    d.legallyEffective.seen m.asOf "Gerichtliche Todeserklärung wurde wirksam" [src],
    (match d.declared.when?,d.legallyEffective.when? with
    | some pronounced,some operative => .all [
      .check "Wirksamkeit der Todeserklärung liegt bei oder nach ihrem Erlass" (pronounced.noLaterThan operative),
      strictBefore src "Wirksame Todeserklärung liegt vor Eingehung der neuen Ehe" operative m.wedding]
    | _,_ => gap src "Erlass und Wirksamkeit der Todeserklärung sind gegenüber der neuen Eheschließung eingeordnet"),
    fact src "Die zugeordnete Todeserklärung wurde nach dem anwendbaren Recht wirksam" d.effectiveDeclarationUnderApplicableLaw,
    m.declarationStillOperativeWhenWedding src,
    fact src "Die bezeichnete neue Ehe ist rechtlich geschlossen" m.currentMarriageLegallyConcluded,
    fact src "Die frühere Ehe hätte ohne die Todeserklärung bei der neuen Eheschließung noch bestanden"
      m.earlierMarriageWouldHaveStillExistedApartFromTheDeclaration,
    fact src "Der für tot erklärte Ehegatte lebte bei der neuen Eheschließung tatsächlich"
      m.missingSpouseActuallyAliveAtNewWedding]

structure KnowledgeOfLife where
  newMarriage : Key
  declaration : String
  person : String
  atWedding : Moment
  refersToLifeAt : Moment
  knewThatTheMissingSpouseWasAliveAtDeclaration : Evidence := .unknown
  deriving Repr

def KnowledgeOfLife.concerning (k : KnowledgeOfLife) (m : Remarriage) (who src : String) : Guard :=
  if k.newMarriage == m.current.key && k.declaration == m.declaration.order && k.person == who &&
      sameTime k.atWedding m.wedding && m.declaration.declared.when?.any (sameTime k.refersToLifeAt) then
    fact src "Diese Person wusste bei der neuen Eheschließung, dass der für tot erklärte Ehegatte bei der Todeserklärung noch lebte"
      k.knewThatTheMissingSpouseWasAliveAtDeclaration
  else gap src "Kenntnis betrifft die richtige Person beim Eheschluss und das Leben im tatsächlichen Zeitpunkt der Todeserklärung"

structure WeddingReview where
  history : Remarriage
  remarryingKnowledge : KnowledgeOfLife
  otherKnowledge : KnowledgeOfLife
  deriving Repr

def WeddingReview.bothKnew (w : WeddingReview) (src : String) : Guard :=
  let m := w.history
  .all [w.remarryingKnowledge.concerning m m.remarrying src,w.otherKnowledge.concerning m m.otherNewSpouse src]

def WeddingReview.previousMarriageDissolved (w : WeddingReview) : Guard :=
  .all [w.history.bound priorDissolutionSource,.deny (w.bothKnew priorDissolutionSource)]

def WeddingReview.afterCancellation (w : WeddingReview) : Guard := .all [w.previousMarriageDissolved,
  match w.history.cancellation with
  | .cancelled a => .all [a.bound w.history permanentSource,
    match a.effective.when? with
    | some time => strictBefore permanentSource "Aufhebung der Todeserklärung liegt nach der neuen Eheschließung" w.history.wedding time
    | none => gap permanentSource "Spätere Aufhebung ist zeitlich eingeordnet"]
  | .noneThroughWedding _ | .unknown => gap permanentSource "Späterer Aufhebungsbeschluss ist belegt"
  | .disputed => fact permanentSource "Spätere Aufhebung ist streitig" .disputed]

def WeddingReview.rules (w : WeddingReview) : List (Branch String) :=
  let m := w.history
  let bigamy := .all [m.bound bigamySource,w.bothKnew bigamySource]
  let revokeAt := match m.cancellation with | .cancelled a => a.effective.when?.bind Moment.tick? | _ => none
  [emit "new-marriage-may-be-annulled-for-prior-marriage-only-with-mutual-knowledge" m.current.key.marriage
    "Die beiderseitige Kenntnis lässt die Aufhebung der neuen Ehe wegen eines Verstoßes gegen § 1306 nach dieser Sonderregel zu."
    [bigamySource] bigamy m.wedding.tick?,
   emit "remarriage-after-declaration-of-death-dissolves-earlier-marriage" m.earlier.marriage
    "Die frühere Ehe ist seit der Schließung der neuen Ehe aufgelöst."
    [priorDissolutionSource] w.previousMarriageDissolved m.wedding.tick?,
   emit "earlier-marriage-remains-dissolved-when-declaration-is-set-aside" m.earlier.marriage
    "Die frühere Ehe bleibt auch nach Aufhebung der Todeserklärung aufgelöst."
    [permanentSource] w.afterCancellation revokeAt]

structure LivingAtPetition where
  declaration : String
  person : String
  petition : String
  asAt : Moment
  stillAlive : Evidence := .unknown
  deriving Repr

def LivingAtPetition.bound (l : LivingAtPetition) (m : Remarriage) (p : Petition) : Guard :=
  if l.declaration == m.declaration.order && l.person == m.declaration.missing && l.petition == p.id &&
      sameTime l.asAt p.filed then
    fact standingSource "Der für tot erklärte frühere Ehegatte lebt bei dem konkreten Aufhebungsantrag noch" l.stillAlive
  else gap standingSource "Fortdauer des Lebens ist für genau diesen Antrag und den für tot erklärten Ehegatten festgestellt"

structure Discovery where
  marriage : Key
  declaration : String
  missing : String
  remarrying : String
  learned : Observation
  knowledgeOfActualContinuedLife : Evidence := .unknown
  deriving Repr

def Discovery.applies (d : Discovery) (m : Remarriage) (p : Petition) : Guard :=
  let src := discoverySource
  if d.marriage == m.current.key && d.declaration == m.declaration.order && d.missing == m.declaration.missing &&
      d.remarrying == m.remarrying then .all [
    d.learned.seen m.asOf "Der frühere Ehegatte hat Kenntnis vom Fortleben erlangt" [src],
    (match d.learned.when? with
    | some when => .all [
      .check "Kenntnis vom Fortleben ist spätestens bei diesem Antrag erlangt" (when.noLaterThan p.filed),
      if m.wedding.noLaterThan when then .top
      else gap src "Fristbeginn im Verhältnis zu einem vor der neuen Eheschließung angegebenen Kenntniszeitpunkt ist geklärt"]
    | none => gap src "Datum der Kenntnis vom Fortleben ist festgestellt"),
    fact src "Die festgestellte Kenntnis betrifft das tatsächliche Fortleben genau des für tot erklärten Ehegatten"
      d.knowledgeOfActualContinuedLife]
  else gap src "Kenntnis des früheren Ehegatten vom Leben dieser Person ist derselben Todeserklärung zugeordnet"

structure SpecialPetition where
  wedding : WeddingReview
  caseId : String
  petition : Petition
  living : LivingAtPetition
  discovery : Discovery
  timeFile : TimeFile
  restoration : Option RestoredCapacityWindow := none
  deriving Repr

def SpecialPetition.procedureCase (s : SpecialPetition) : GroundReview :=
  let m := s.wedding.history
  ⟨m.current,s.caseId,.other,m.remarrying,.yes,.yes⟩

def SpecialPetition.standing (s : SpecialPetition) : Guard :=
  let w := s.wedding
  let m := w.history
  let p := s.petition
  let src := standingSource
  .all [m.bound src,p.filing s.procedureCase [src],s.living.bound m p,
    .deny (w.remarryingKnowledge.concerning m m.remarrying src),
    match p.role with
    | .spouse capacity _ => .all [.check "Diesen eigenen Antrag stellt der erneut verheiratete frühere Ehegatte"
        (p.applicant == m.remarrying),fact src "Der frühere Ehegatte kann genau diesen Antrag selbst stellen" capacity]
    | .legalRepresentative who incapable _ allowed => .all [
      .check "Dieser Antrag richtet sich zugunsten des vertretenen früheren Ehegatten auf Aufhebung der neuen Ehe"
        (who == m.remarrying && who != p.applicant),
      fact src "Der frühere Ehegatte ist zum Antragszeitpunkt geschäftsunfähig" incapable,
      fact src "Die gesetzliche Vertretungsbefugnis für genau dieses Aufhebungsverfahren ist belegt" allowed]
    | .unknown => gap src "Rolle des Antragstellers für das Begehren des früheren Ehegatten ist geprüft"
    | .disputed => fact src "Rolle des Antragstellers ist streitig" .disputed
    | _ => .bottom]

private def SpecialPetition.withinPeriod (s : SpecialPetition) (q : TimeFile) (begin : Option Moment)
    (duration : Deadlines.Span) (src : String) : Guard :=
  match begin with
  | none => gap src "Der rechtlich maßgebliche Fristbeginn ist festgestellt"
  | some date =>
    let timely (last : Deadlines.Date) := compare s.petition.filed.day last != .gt
    let nominal := (Deadlines.periodEnd date.day .event duration).toOption.map (·.lastDay)
    if nominal.any timely then .top
    else match q.adjustedEnd s.procedureCase s.petition date.day duration with
      | some final => .check "Der gerichtliche Antrag ist spätestens am gesetzlich angepassten letzten Tag eingegangen" (timely final)
      | none => gap protectionSource "Kalendergrenze nach der entsprechenden Anwendung der Fristschutzregeln ist geklärt"

def SpecialPetition.ordinary (s : SpecialPetition) : Guard := .all [s.standing,
  s.discovery.applies s.wedding.history s.petition,
  s.withinPeriod s.timeFile s.discovery.learned.when? (.years 1) annualSource]

def SpecialPetition.restored (s : SpecialPetition) : Guard :=
  let src := protectionSource
  let h := s.wedding.history
  let p := s.petition
  match s.restoration with
  | none => gap src "Besonderer Antrag nach Wiedererlangung der Geschäftsfähigkeit ist geprüft"
  | some w =>
    let q := match w.additionalTimeProtectionAppliesCorrespondingly,s.timeFile.force,s.timeFile.minimum with
      | .yes,_,_ | _,[],.noneReviewed .yes => s.timeFile
      | .no,_,_ => {s.timeFile with force := [],minimum := .noneReviewed .yes}
      | _,_,_ => {s.timeFile with completeForDeterminingDeadline := .unknown}
    .all [s.standing,
      .check "Wegfall der Geschäftsunfähigkeit, früherer Ehegatte und eigener Aufhebungsantrag sind zugeordnet"
        (w.marriage == h.current.key && w.caseId == s.caseId && w.spouse == h.remarrying && p.applicant == w.spouse),
      (match p.role with | .spouse .. => .top | _ => .bottom),
      w.recovered.seen h.asOf "Geschäftsfähigkeit des früheren Ehegatten ist wiederhergestellt" [src],
      (match w.recovered.when? with
      | some t => .check "Eigener Antrag folgte dem für diese Ehe maßgeblichen Wegfall der Geschäftsunfähigkeit"
          (h.wedding.noLaterThan t && t.noLaterThan p.filed)
      | none => gap src "Wegfall der Geschäftsunfähigkeit ist zeitlich eingeordnet"),
      fact src "Geschäftsunfähigkeit und ihr Wegfall sind für diesen früheren Ehegatten festgestellt"
        w.incapacityAndRestorationLegallyConfirmed,
      fact src "Der gesetzliche Vertreter hat den Antrag nicht rechtzeitig gestellt"
        w.representativeHadNotPetitionedInTime,
      s.withinPeriod q w.recovered.when? (.months 6) src]

def SpecialPetition.rules (s : SpecialPetition) : List (Branch String) :=
  let time := s.petition.filed.tick?
  let m := s.wedding.history.current
  [emit "remarrying-former-spouse-may-petition-for-annulment" m.key.marriage
    "Der erneut verheiratete frühere Ehegatte ist für den bezeichneten besonderen Aufhebungsantrag berechtigt."
    [standingSource] s.standing time,
   emit "annulment-period-begins-with-knowledge-of-continued-life" m.key.marriage
    "Die Jahresfrist beginnt mit der konkret festgestellten Kenntnis vom Fortleben des für tot erklärten Ehegatten."
    [discoverySource] (.all [s.standing,s.discovery.applies s.wedding.history s.petition]) (s.discovery.learned.when?.bind Moment.tick?),
   emit "special-annulment-application-within-one-year" m.key.marriage
    "Der Antrag wahrt die Jahresfrist unter den anwendbaren Fristschutzregeln."
    [annualSource,protectionSource] s.ordinary time,
   emit "special-annulment-application-after-restored-capacity" m.key.marriage
    "Der eigene Antrag wahrt das besondere Sechsmonatsfenster nach Wiedererlangung der Geschäftsfähigkeit."
    [protectionSource] s.restored time]

structure CorrespondingEffects where
  outcome : FinalAnnulment
  petition : SpecialPetition
  decidedOnTheSpecialGroundUnderSection1320 : Evidence := .unknown
  deriving Repr

def CorrespondingEffects.applies (e : CorrespondingEffects) : Guard :=
  let src := effectsSource
  let f := e.outcome
  let p := e.petition.petition
  let m := e.petition.wedding.history.current
  .all [f.effective,
    .check "Aufhebungsurteil und der besondere Antrag betreffen dieselbe neue Ehe und dasselbe Verfahren"
      (f.marriage.key == m.key && f.marriage.atTime == m.atTime && f.application.id == p.id &&
        f.application.docket == p.caseId && f.application.applicant == p.applicant && f.application.court == p.court &&
        f.application.received.time == p.filed.tick?),
    fact src "Die rechtskräftige Entscheidung beruht auf dem besonderen Aufhebungsgrund nach § 1320"
      e.decidedOnTheSpecialGroundUnderSection1320]

def CorrespondingEffects.rule (e : CorrespondingEffects) : Branch String :=
  emit "annulment-after-declaration-of-death-applies-section-1318-correspondingly" e.outcome.marriage.key.marriage
    "Für die Folgen der rechtskräftigen Aufhebung der neuen Ehe gilt § 1318 entsprechend."
    [effectsSource] e.applies e.outcome.effectiveAt

namespace Examples

open Std.Time
open KinshipAndParentage (Event)
open MarriageAnnulmentGrounds (JudicialApplication AnnulmentOrder)

private def calendar := PlainDate.ofYearMonthDayClip
private def day (year : Int) (month : Month.Ordinal) (d : Day.Ordinal) : Moment := ⟨calendar year month d,0⟩
private def stamp (t : Moment) : Tick := t.tick?.getD 0
private def wedding : Moment := day 2027 6 15
private def asOf : Moment := day 2030 7 20
private def earlier : Key := ⟨"Vorehe C1","Kim","Isa"⟩
private def key : Key := ⟨"Neue Ehe E2","Kim","Sam"⟩
private def c : Case := ⟨key,stamp wedding,stamp asOf,.yes,.yes⟩
private def dateOfDeclaration : Moment := day 2027 5 1
private def dateOfPresumedDeath : Moment := day 2021 4 3
private def declared : DeathDeclaration :=
  ⟨earlier,"Isa","Amtsgericht Ost","Akte T10","Todeserklärung T11",.occurred dateOfDeclaration,
    .occurred (day 2027 5 24),.occurred dateOfPresumedDeath,.yes⟩
private def original : Remarriage := ⟨c,wedding,asOf,earlier,"Kim",declared,.noneThroughWedding .yes,.yes,.yes,.yes⟩
private def knows (who : String) (e : Evidence) : KnowledgeOfLife := ⟨key,declared.order,who,wedding,dateOfDeclaration,e⟩
private def review : WeddingReview := ⟨original,knows "Kim" .no,knows "Sam" .yes⟩
private def both : WeddingReview := {review with remarryingKnowledge := knows "Kim" .yes}
private def cancellation : Cancellation :=
  ⟨declared.order,earlier,declared.missing,"Aufhebung A4",.occurred (day 2029 8 12),.yes⟩

private def beforeCancellation : WeddingReview :=
  let cutoff := day 2028 6 12
  {review with history := {original with current.asOf := stamp cutoff,asOf := cutoff,cancellation := .cancelled cancellation}}

private def court := "Familiengericht Mitte"
private def docket := "Verfahren V43"
private def petition (filed : Moment) : Petition := ⟨key,docket,"Antrag P8","Kim",court,filed,.yes,.spouse .yes .no⟩
private def discovered : Moment := day 2028 2 29
private def discovery : Discovery := ⟨key,declared.order,declared.missing,"Kim",.occurred discovered,.yes⟩
private def receivedAt : Moment := day 2029 2 28
private def holidays : Deadlines.Holidays := [
  ⟨calendar 2029 2 28,court,.no⟩,⟨calendar 2029 3 5,court,.no⟩,⟨calendar 2029 10 12,court,.no⟩]
private def dates : TimeFile :=
  ⟨key,docket,(petition receivedAt).id,[],.noneReviewed .yes,.yes,.yes,.yes,court,.yes,holidays,2500,7⟩
private def requested (p : Petition) : SpecialPetition :=
  ⟨review,docket,p,⟨declared.order,declared.missing,p.id,p.filed,.yes⟩,discovery,dates,none⟩
private def normal : SpecialPetition := requested (petition receivedAt)
private def recoveredAt : Moment := day 2029 4 12
private def recovery : RestoredCapacityWindow := ⟨key,docket,"Kim",.occurred recoveredAt,.yes,.yes,.yes⟩
private def restorationPetition := requested (petition (day 2029 10 12))
private def afterProtection := requested (petition (day 2029 10 13))
private def protectedTime : TimeFile :=
  {dates with minimum := .afterLegalCapacityOrRepresentationRestored recoveredAt.day .yes .yes}
private def force : MarriageAnnulmentProcedure.ForceObstruction :=
  ⟨docket,normal.petition.id,"Höhere Gewalt H16",.known (calendar 2029 2 26),.known (calendar 2029 3 3),
    .known (calendar 2028 8 29),.yes,.yes⟩
private def afterObstruction : SpecialPetition :=
  {requested (petition (day 2029 3 4)) with timeFile.force := [force]}
private def orderPetition : JudicialApplication :=
  ⟨key,docket,court,normal.petition.id,normal.petition.applicant,Event.known (stamp receivedAt),.yes⟩
private def order : AnnulmentOrder :=
  ⟨key,docket,court,orderPetition.id,"Beschluss BE22",.annulsMarriage,
    Event.known (stamp (day 2029 3 15)),Event.known (stamp (day 2029 4 20)),.yes,.yes⟩
private def ordered : CorrespondingEffects := ⟨⟨c,orderPetition,order⟩,normal,.yes⟩

private def openFinding (g : Guard) : Bool := !g.established && !g.established false
private def found (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  rows.any fun b => b.id == id && b.guard.established polarity

set_option maxHeartbeats 43000000
set_option maxRecDepth 16000

theorem both_spouses_must_know_of_life_at_the_declaration_for_the_special_bigamy_path :
    let id := "new-marriage-may-be-annulled-for-prior-marriage-only-with-mutual-knowledge"
    let wrongDate := {both with remarryingKnowledge.refersToLifeAt := dateOfPresumedDeath}
    found both.rules id && found review.rules id false &&
    (wrongDate.rules.find? (·.id == id)).any (fun b => openFinding b.guard) &&
    found {both with history.missingSpouseActuallyAliveAtNewWedding := .no}.rules id false := by decide

theorem lack_of_one_spouses_knowledge_dissolves_the_earlier_marriage_and_later_cancellation_does_not_revive_it :
    let after := {review with history.cancellation := .cancelled cancellation}
    let prior := {review with history.cancellation := .cancelled {cancellation with effective := .occurred (day 2027 6 1)}}
    (review.previousMarriageDissolved).established && (after.afterCancellation).established &&
    beforeCancellation.previousMarriageDissolved.established && beforeCancellation.afterCancellation.established false &&
    (prior.previousMarriageDissolved).established false && (both.previousMarriageDissolved).established false &&
    openFinding {review with history.declaration.legallyEffective := .occurred wedding}.previousMarriageDissolved &&
    openFinding {review with remarryingKnowledge := knows "Kim" .unknown}.previousMarriageDissolved := by decide

theorem the_remarrying_spouse_can_petition_if_the_missing_person_lives_and_prior_knowledge_is_excluded :
    normal.standing.established &&
    {normal with petition.applicant := "Sam"}.standing.established false &&
    {normal with petition.applicant := "Isa"}.standing.established false &&
    {normal with wedding := both}.standing.established false &&
    {normal with living.stillAlive := .no}.standing.established false &&
    openFinding {normal with living.person := "Ein anderer Verschollener"}.standing &&
    {normal with petition.role := .legalRepresentative "Kim" .no .no .yes,petition.applicant := "Bea"}.standing.established false := by decide

theorem the_one_year_period_runs_from_the_remarrying_spouses_actual_knowledge :
    let late := requested (petition (day 2029 3 1))
    let wrong := {normal with discovery.remarrying := "Sam"}
    let future := {normal with discovery.learned := .occurred (day 2029 3 1)}
    normal.ordinary.established && late.ordinary.established false &&
    future.ordinary.established false && openFinding wrong.ordinary := by decide

theorem the_adjusted_period_and_the_restored_capacity_window_are_distinct :
    restorationPetition.ordinary.established false &&
    {restorationPetition with timeFile := protectedTime}.ordinary.established &&
    afterObstruction.ordinary.established && {afterObstruction with timeFile.force := []}.ordinary.established false &&
    {restorationPetition with restoration := some recovery}.restored.established &&
    {afterProtection with restoration := some recovery}.restored.established false &&
    {restorationPetition with restoration := some {recovery with representativeHadNotPetitionedInTime := .no}}.restored.established false := by decide

theorem the_corresponding_effects_require_a_final_annulment_in_the_exact_special_proceeding :
    ordered.applies.established &&
    {ordered with outcome.order.finalityOfThisExactOrder := .no}.applies.established false &&
    {ordered with decidedOnTheSpecialGroundUnderSection1320 := .no}.applies.established false &&
    {ordered with petition.petition.caseId := "Anderes Verfahren"}.applies.established false := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"MAD-" ++ id,description,rows,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "BOTH-KNEW-THE-FORMER-SPOUSE-LIVED" "Bei der neuen Heirat wussten beide, dass der für tot erklärte Ehegatte im Zeitpunkt der gerichtlichen Todeserklärung lebte."
    both.rules,
  demo "ONE-LACKS-KNOWLEDGE" "Nur ein Ehegatte kannte das Fortleben im Zeitpunkt der Todeserklärung."
    review.rules,
  demo "PRIOR-MARRIAGE-STAYS-DISSOLVED" "Die Todeserklärung wurde nach der neuen Eheschließung rechtswirksam aufgehoben."
    {review with history.cancellation := .cancelled cancellation}.rules,
  ⟨"MAD-REVIEW-BEFORE-CANCELLATION", "Die später dokumentierte Aufhebung lag bei dem nachträglich geprüften früheren Stichtag noch nicht vor. Die frühere Ehe wurde beim Eheschluss aufgelöst.",
    beforeCancellation.rules,beforeCancellation.history.asOf.tick?,[],[]⟩,
  demo "SPECIAL-APPLICATION-FILE-ON-TIME" "Der erneut verheiratete frühere Ehegatte erfuhr am Schalttag vom Fortleben und stellt im Folgejahr Ende Februar den Antrag."
    normal.rules,
  demo "SPECIAL-APPLICATION-FILE-LATE" "Bei bekanntem Fortleben geht der Antrag erst nach Ende der Jahresfrist ein."
    (requested (petition (day 2029 3 1))).rules,
  demo "SPECIAL-APPLICATION-WITH-PRIOR-KNOWLEDGE" "Der erneut verheiratete Ehegatte kannte das frühere Fortleben bei der neuen Eheschließung."
    {normal with wedding := both}.rules,
  demo "SUSPENDED-COMPLETION" "Infolge fehlender gesetzlicher Vertretung und ihrer späteren Behebung läuft die angepasste Frist erst später ab."
    {restorationPetition with timeFile := protectedTime}.rules,
  demo "FORCE-SUSPENDS-ANNUAL-PERIOD" "Ein belegtes Hindernis durch höhere Gewalt hemmt den Fristlauf während der letzten sechs Monate."
    afterObstruction.rules,
  demo "RESTORED-CAPACITY" "Der frühere Ehegatte stellt nach Wiedererlangung der Geschäftsfähigkeit einen eigenen Antrag. Sein Vertreter hatte die Frist versäumt."
    {restorationPetition with restoration := some recovery}.rules,
  demo "CORRESPONDING-EFFECTS" "Das Familiengericht hat die neue Ehe rechtskräftig auf den besonderen Antrag aufgehoben."
    [ordered.rule],
  demo "EFFECTS-AS-LONG-AS-FINALITY-IS-OPEN" "Der Beschluss über den besonderen Aufhebungsantrag ist ausgesprochen. Seine Rechtskraft ist noch ungeklärt."
    [{ordered with outcome.order.finalityOfThisExactOrder := .unknown}.rule]]

end Examples

def package : Package :=
  ⟨"marriage-annulment-effects","Folgen der Eheaufhebung und neue Ehe nach Todeserklärung (§§ 1318–1320 BGB)",
    MarriageAnnulmentEffects.Examples.cases ++ Examples.cases⟩

end GermanLegalLean.BGB.MarriageAfterDeclarationOfDeath
