import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.ModernisationFollowUp
import GermanLegalLean.Statutes.BGB.ResidentialRentAgreements

namespace GermanLegalLean.BGB.RentIncreaseSpecialTermination

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date dateText)
open LeaseNoticeEvidence (Access)
open LeaseObligationsAndRentReduction (LeaseRef)
open ModernisationFollowUp (CalendarPolicy DeadlineWindow closeOfFollowingMonth)
open Obligations (Datum)
open ResidentialRentAgreements (Scope UnilateralDemand ProtectedRentClause premise missing issue)

abbrev triggerSource := "bgb.561.1.1.claim-under-558-or-559-opens-tenants-right"
abbrev exerciseSource := "bgb.561.1.1.exercise-by-close-of-second-following-month"
abbrev terminationSource := "bgb.561.1.1.extraordinary-termination-at-close-of-second-month-after-exercise-period"
abbrev barredIncreaseSource := "bgb.561.1.2.effective-termination-prevents-the-increase"
abbrev protectionSource := "bgb.561.2.1.adverse-agreement-ineffective"

private def accessIssueTime : Access → Tick
  | .assessed e => e.stamp.madeAt
  | .fromReceipt r => r.madeAt

private def provenAccess (access : Option Access) (id addressee : String) (made actual : Observation)
    (s : Scope) (source : String) (read : Moment → Moment → Guard) : Guard :=
  let observed := Guard.all [made.seen s.atTime "Die bezeichnete Erklärung wurde abgegeben" [source],
    actual.seen s.atTime "Die bezeichnete Erklärung ging der konkret zugeordneten Vertragspartei zu" [source],
    s.during made source,s.during actual source]
  match s.atTime.tick?,made.when?,actual.when?,access with
  | some reviewed,some issued,some received,some file =>
    let (legal, proven) := Access.recorded access id addressee reviewed source
    .all [legal,
      match proven, received.tick? with
      | some authentic, some claimed =>
        if issued.tick? == some (accessIssueTime file) && authentic == claimed && issued.noLaterThan received then
          .all [observed,read issued received]
        else premise source "Abgabezeit oder Zugang im Fall widersprechen dem zugeordneten Zugangsbeleg" .disputed
      | _,_ => .all [observed,missing source "Rechtlich zugeordneter Zeitpunkt des Zugangs dieser Erklärung"]]
  | _,_,_,_ => .all [observed,missing source "Zeitliche Zuordnung von Abgabe und Zugang dieser Erklärung"]

structure IncreaseNotice where
  demand : UnilateralDemand
  received : Observation := .unknown
  access : Option Access := none
  isConcreteAssertionOfIncrease : Evidence := .unknown
  isSection559ForSimplifiedCalculation : Evidence := .unknown
  deriving Repr

def IncreaseNotice.rightOpened (n : IncreaseNotice) (s : Scope) : Guard := .all [
  (match n.demand.statutoryRoute with
   | .comparativeRent558 | .modernisation559 => .top
   | .simplified559c => premise triggerSource "Die konkrete vereinfachte Berechnung gehört rechtlich zur geltend gemachten Erhöhung nach § 559"
       n.isSection559ForSimplifiedCalculation
   | .unknown => missing triggerSource "Das konkrete Erhöhungsverlangen beruht rechtlich auf § 558 oder § 559"
   | .disputed => premise triggerSource "Der Mieterhöhungsweg ist streitig" .disputed
   | _ => .bottom),
  premise triggerSource "Das Schreiben macht die Erhöhung der Miete konkret geltend" n.isConcreteAssertionOfIncrease,
  provenAccess n.access n.demand.id n.demand.tenant n.demand.made n.received s triggerSource (fun _ _ => n.demand.bound s)]

def exercisePeriod (access : Moment) (policy : CalendarPolicy) : DeadlineWindow :=
  ⟨closeOfFollowingMonth access.day 2,policy⟩

def nominalTerminationEnd (access : Moment) : Date := (closeOfFollowingMonth access.day 4).lastDay

inductive TerminationCalendar where
  | regular (nominalEndLegallyApplicable : Evidence)
  | separatelyEstablished (lastDayOfTenancy : Date) (legallyCalculatedFromEndOfExercisePeriod : Evidence)
  | unknown | disputed
  deriving Repr

def TerminationCalendar.legalEnd (c : TerminationCalendar) (access : Moment) (read : Date → Guard) : Guard :=
  match c with
  | .regular verified => .all [premise terminationSource
      "Der gesetzliche Beendigungstermin folgt für diesen Fall zwei Kalendermonate nach dem bezeichneten Ende der Überlegungsfrist" verified,
    read (nominalTerminationEnd access)]
  | .separatelyEstablished day legal => .all [
      premise terminationSource "Der im Fall beurteilte Beendigungstag ist aus dem rechtlich bestimmten Ende der Überlegungsfrist berechnet" legal,
      .check "Das rechtlich beurteilte Ende ist ein Monatsablauf nach Zugang des Erhöhungsverlangens"
        ((compare access.day day).isLT && (closeOfFollowingMonth day 0).lastDay == day),
      read day]
  | .unknown => missing terminationSource "Gesetzlicher Endtermin aus dem rechtlich festgestellten Ablauf der Überlegungsfrist"
  | .disputed => premise terminationSource "Gesetzlicher Beendigungstermin der Sonderkündigung ist streitig" .disputed

structure ExerciseDates where
  lease : LeaseRef
  demand : String
  received : Moment
  exerciseCalendar : CalendarPolicy := .unknown
  endCalendar : TerminationCalendar := .unknown
  deriving Repr

def ExerciseDates.bound (a : ExerciseDates) (n : IncreaseNotice) (received : Moment) (source : String) : Guard :=
  if a.lease == n.demand.lease && a.demand == n.demand.id &&
      a.received.noLaterThan received && received.noLaterThan a.received then .top
  else missing source "Fristakte betrifft dasselbe Erhöhungsverlangen, denselben Mietvertrag und denselben Zugang"

def IncreaseNotice.windowStillOpen (n : IncreaseNotice) (a : ExerciseDates) (s : Scope) : Guard := .all [
  n.rightOpened s,
  match n.received.when? with
  | some access => .all [a.bound n access exerciseSource,(exercisePeriod access a.exerciseCalendar).timely s.atTime exerciseSource]
  | none => missing exerciseSource "Für die Überlegungsfrist maßgeblicher Zugang der Erhöhung"]

structure Exit where
  lease : LeaseRef
  increase : String
  id : String
  tenant : String
  landlord : String
  made : Observation := .unknown
  received : Observation := .unknown
  access : Option Access := none
  writing : Form.Facts := {}
  endsAtCloseOf : Datum Date := .unknown
  exercisesThisSpecialRight : Evidence := .unknown
  deriving Repr

/-- Bei gleichem Ablauf reicht die Mietzeit bis unmittelbar vor diesen Zeitpunkt. -/
def leaseReachesEnd (s : Scope) (lastDay : Date) : Guard :=
  match (Moment.mk (lastDay.addDays 1) 0).tick? with
  | some endTime => .check "Das Mietverhältnis reicht bis unmittelbar vor den gesetzlichen Ablauf"
      (s.lease.period.beginsAt < endTime && s.lease.period.endsBefore.all (endTime ≤ ·))
  | none => missing terminationSource "Der gesetzliche Ablauf ist dem Verlauf des Mietverhältnisses zeitlich zugeordnet"

def Exit.effective (e : Exit) (n : IncreaseNotice) (a : ExerciseDates) (s : Scope) : Guard := .all [
  n.rightOpened s,
  if e.lease == n.demand.lease && e.increase == n.demand.id &&
      e.tenant == n.demand.tenant && e.landlord == n.demand.landlord then
    .check "Die Sonderkündigung ist konkret bezeichnet" !e.id.isEmpty
  else missing triggerSource "Sonderkündigung gehört zu diesem Erhöhungsverlangen und zu denselben Mietparteien",
  premise triggerSource "Die Erklärung übt das Sonderkündigungsrecht aus, das für dieses Erhöhungsverlangen eröffnet ist"
    e.exercisesThisSpecialRight,
  (if e.writing.declarations.isContract then .bottom else Form.writtenForm e.writing),
  provenAccess e.access e.id e.landlord e.made e.received s exerciseSource fun issued reached =>
    match n.received.when? with
    | some access => .all [a.bound n access exerciseSource,
      .check "Sonderkündigung ist seit dem Zugang des Erhöhungsverlangens erklärt" (access.noLaterThan issued),
      (exercisePeriod access a.exerciseCalendar).timely reached exerciseSource,
      a.endCalendar.legalEnd access fun last =>
        e.endsAtCloseOf.checked "In der konkret geprüften Kündigung rechtlich erklärter Beendigungstag" [terminationSource] fun target => .all [
          .check s!"Der Kündigungstermin entspricht dem Ablauf des {dateText last}" (target == last),
          .check "Die Kündigung ist spätestens zum erklärten Beendigungstag zugegangen" ((compare reached.day target).isLE),
          leaseReachesEnd s target]]
    | none => missing exerciseSource "Für den Fristbeginn maßgeblicher Zugang des Erhöhungsverlangens"]

def IncreaseNotice.findings (n : IncreaseNotice) (a : ExerciseDates) (s : Scope) : List (Branch String) :=
  let subject := n.demand.lease.subject ++ " · " ++ n.demand.id
  [issue "561-claim-opens-special-termination-right" [triggerSource] subject
    "Das konkret geltend gemachte Erhöhungsverlangen eröffnet das Sonderkündigungsrecht des Mieters."
    (n.rightOpened s) (n.received.when?.bind Moment.tick?),
   issue "561-exercise-period-still-open" [exerciseSource] subject
    "Im Bewertungszeitpunkt ist die Frist für den Zugang der Sonderkündigung noch nicht abgelaufen."
    (n.windowStillOpen a s) s.atTime.tick?]

def Exit.findings (e : Exit) (n : IncreaseNotice) (a : ExerciseDates) (s : Scope) : List (Branch String) :=
  let guard := e.effective n a s
  let subject := n.demand.lease.subject ++ " · " ++ n.demand.id
  [issue "561-tenant-effective-extraordinary-termination" [exerciseSource,terminationSource] (subject ++ " · " ++ e.id)
    (match e.endsAtCloseOf.value? with
     | some day => s!"Die Sonderkündigung beendet das Mietverhältnis mit Ablauf des {dateText day}."
     | none => "Die Sonderkündigung beendet das Mietverhältnis zum gesetzlich maßgeblichen Monatsablauf.") guard
    (e.endsAtCloseOf.value?.bind (fun day => (Moment.mk (day.addDays 1) 0).tick?)),
   issue "561-this-increase-does-not-take-effect" [barredIncreaseSource] subject
    "Wegen der wirksamen Sonderkündigung tritt die konkret bezeichnete Mieterhöhung nicht ein."
    guard (e.received.when?.bind Moment.tick?)]

def protection (clause : ProtectedRentClause) (s : Scope) : Branch String :=
  issue "561-adverse-agreement-ineffective" [protectionSource] (clause.agreement.lease.subject ++ " · " ++ clause.agreement.id)
    "Die Vereinbarung ist im geprüften Umfang der zum Nachteil des Mieters von § 561 abweichenden Regelung unwirksam."
    (clause.ineffectiveUnder s protectionSource) s.atTime.tick?

namespace Examples

open Std.Time

set_option maxHeartbeats 7500000
set_option maxRecDepth 12000

private def atDay (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,second⟩
private def stamp (time : Moment) : Tick := time.tick?.getD 0
private def key : LeaseRef := ⟨"Vertrag H51","Wohnung R31","Daniel","Mariam"⟩
private def lease : LeaseObligationsAndRentReduction.LeaseContext := ⟨key,
  ⟨"Wohnraummietvertrag H51",stamp (atDay 2026 1 1),.yes⟩,
  ⟨stamp (atDay 2026 1 1),none,stamp (atDay 2030 12 31),.yes⟩,stamp (atDay 2030 12 31),.residential,.yes,.yes,.yes⟩
private def scopeAt (reviewed : Moment) : Scope := ⟨
  ⟨lease,stamp reviewed,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩,reviewed,.expresslyExcluded⟩
private def dateReceived := atDay 2027 11 29 51000
private def dateMade := atDay 2027 11 25 54000
private def asOf := atDay 2028 5 2
private def scope := scopeAt asOf
private def accessFor (id receiver : String) (issued received : Moment) : Option Access :=
  some (.assessed ⟨id,receiver,⟨stamp issued,stamp received,.yes,.yes⟩,.yes⟩)
private def notice : IncreaseNotice := ⟨⟨key,"Zustimmungsverlangen Z29",key.landlord,key.tenant,.occurred dateMade,.yes,
  .comparativeRent558,.no,.no,.no⟩,.occurred dateReceived,accessFor "Zustimmungsverlangen Z29" key.tenant dateMade dateReceived,.yes,.unknown⟩
private def dates : ExerciseDates := ⟨key,notice.demand.id,dateReceived,.unadjusted .yes,.regular .yes⟩
private def lastDay := (atDay 2028 3 31).day
private def signed : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def exitOn (made received : Moment) : Exit := ⟨key,notice.demand.id,"Sonderkündigung K18",key.tenant,key.landlord,
  .occurred made,.occurred received,accessFor "Sonderkündigung K18" key.landlord made received,signed,.found lastDay,.yes⟩
private def earlyExit := exitOn (atDay 2027 12 4) (atDay 2027 12 6)
private def lastExit := exitOn (atDay 2028 1 28) (atDay 2028 1 31 86399)
private def lateExit := exitOn (atDay 2028 1 28) (atDay 2028 2 1)
private def conflictingExit : Exit := {earlyExit with
  access := accessFor earlyExit.id key.landlord (atDay 2027 11 28) (atDay 2027 12 6)}
private def leaseEndingAt (endTime : Tick) : Scope := {scope with
  residential := {scope.residential with lease := {lease with period := {lease.period with endsBefore := some endTime}}}}
private def waived : ProtectedRentClause := ⟨⟨key,"Verzicht auf Sonderkündigung",key.landlord,key.tenant,
  "Sonderkündigung nach Erhöhungsverlangen",.occurred (atDay 2027 2 1),.yes⟩,.yes⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

theorem concrete_claim_opens_right_despite_material_defect_but_requires_access :
    (notice.demand.permitted scope).established false ∧ (notice.rightOpened scope).established ∧
    ({notice with demand := {notice.demand with statutoryRoute := .modernisation559}}.rightOpened scope).established ∧
    ({notice with demand := {notice.demand with statutoryRoute := .operatingCosts560}}.rightOpened scope).established false ∧
    unresolved ({notice with access := none}.rightOpened scope) := by decide

theorem time_to_exercise_and_termination_date_use_the_notice_at_every_boundary :
    (exercisePeriod dateReceived dates.exerciseCalendar).raw.lastDay = (atDay 2028 1 31).day ∧
    nominalTerminationEnd dateReceived = lastDay ∧
    (earlyExit.effective notice dates scope).established ∧ (lastExit.effective notice dates scope).established ∧
    (lateExit.effective notice dates scope).established false ∧
    ({earlyExit with endsAtCloseOf := .found (atDay 2028 2 29).day}.effective notice dates scope).established false ∧
    unresolved (earlyExit.effective notice {dates with demand := "Andere Erhöhung"} scope) := by decide

theorem both_access_files_bind_their_own_issue_times_before_date_calculation :
    let receipt : Receipt.Case := {
      id := "Zugang K18", description := "Zugang derselben Sonderkündigung"
      declaration := earlyExit.id, addressee := key.landlord
      madeAt := stamp (atDay 2027 11 28), asOf := stamp asOf
      applicableText := .yes, addressedDeclaration := .yes, declarationMade := .yes, inAbsence := .yes
      recipient := .capable, deliveries := [{time := stamp (atDay 2027 12 6),knownContents := .yes}]
      deliveryHistoryClosed := .yes, countermandHistoryClosed := .yes }
    let linkedExit := {earlyExit with access := some (.fromReceipt receipt)}
    let demandStamp := accessFor notice.demand.id key.tenant (atDay 2027 11 24) dateReceived
    let conflictingDemand := {notice with access := demandStamp}
    let independentlyVerified := {linkedExit with access := some (.fromReceipt {receipt with madeAt := stamp (atDay 2027 12 4)})}
    unresolved (conflictingExit.effective notice dates scope) ∧
    unresolved (linkedExit.effective notice dates scope) ∧
    unresolved (conflictingDemand.rightOpened scope) ∧
    (independentlyVerified.effective notice dates scope).established := by decide

theorem tenancy_must_reach_the_statutory_end_and_can_end_at_the_same_boundary :
    let target := stamp (atDay 2028 4 1)
    (earlyExit.effective notice dates (leaseEndingAt (target - 1))).established false ∧
    (earlyExit.effective notice dates (leaseEndingAt target)).established ∧
    (earlyExit.effective notice dates (leaseEndingAt (target + 1))).established := by decide

theorem terminating_the_lease_and_blocking_the_increase_require_the_written_exit :
    let unsignedForm : Form.DeclarationFacts := {
      actualDocument := .yes
      handwrittenNameSignature := .no
      certifiedPaperMark := .no
      actualElectronicDocument := .no}
    let unsigned := {earlyExit with writing := {declarations := .single unsignedForm}}
    (earlyExit.findings notice dates scope).all (·.supported) ∧
    !(unsigned.findings notice dates scope).any (·.supported) ∧
    (protection waived scope).supported ∧
    (protection {waived with harmsTenantByDepartingFromThisProvision := .no} scope).guard.established false := by decide

private def demo (id summary : String) (results : List (Branch String)) : PackageCase :=
  ⟨"RSE-" ++ id,summary,results,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "561-MATERIELL-FEHLERHAFTE-FORDERUNG" "Der Vermieter macht eine Erhöhung nach § 558 geltend. Die materiellen Voraussetzungen des Betrags sind widerlegt."
    (notice.demand.findings scope ++ notice.findings dates scope),
  demo "561-KEINE-BETRIEBSKOSTENKUENDIGUNG" "Die konkret zugeordnete Erklärung betrifft nur eine Änderung nach § 560."
    ({notice with demand := {notice.demand with statutoryRoute := .operatingCosts560}}.findings dates scope),
  demo "561-FRUEHE-KUENDIGUNG-FESTER-TERMIN" "Das Erhöhungsverlangen ging im November zu. Die Kündigung geht schon im Dezember zu und wird zum Ende des folgenden März erklärt."
    (earlyExit.findings notice dates scope),
  demo "561-WIDERSPRUECHLICHE-ABGABE" "Für dieselbe Sonderkündigung sind Abgabezeiten vor und nach Zugang des Erhöhungsverlangens belegt."
    (conflictingExit.findings notice dates scope),
  demo "561-ANDERWEITIG-FRUEHER-BEENDET" "Das Mietverhältnis endet aufgrund eines anderen Beendigungstatbestands schon vor dem gesetzlichen Sonderkündigungstermin."
    (earlyExit.findings notice dates (leaseEndingAt (stamp (atDay 2028 2 1)))),
  demo "561-GLEICHZEITIGES-ENDE" "Ein weiterer Beendigungstatbestand führt zur selben Zeitmarke wie der gesetzliche Sonderkündigungstermin."
    (earlyExit.findings notice dates (leaseEndingAt (stamp (atDay 2028 4 1)))),
  demo "561-ZUGANG-ENDE-JANUAR" "Die Sonderkündigung geht am letzten zulässigen Tag zu. Die konkret verlangte Erhöhung tritt nicht ein."
    (lastExit.findings notice dates scope),
  demo "561-ZUGANG-ZU-SPAET" "Die Sonderkündigung geht am Folgetag nach Ablauf der Überlegungsfrist zu."
    (lateExit.findings notice dates scope),
  demo "561-VERTRAGLICHER-VERZICHT" "Die Parteien haben die Sonderkündigung zum festgestellten Nachteil der Mieterin abbedungen."
    [protection waived scope]]

end Examples

def package : Package := ⟨"rent-increase-special-termination", "Sonderkündigung bei Mieterhöhung § 561 BGB", Examples.cases⟩

end GermanLegalLean.BGB.RentIncreaseSpecialTermination
