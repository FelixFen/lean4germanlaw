import GermanLegalLean.Statutes.BGB.ModernisationFollowUp

namespace GermanLegalLean.BGB.ModernisationHardship

open LeaseObligationsAndRentReduction (LeaseContext LeaseRef ProjectRef)
open MaintenanceAndModernisation (Expense Reimbursement AdvanceRequest issue)
open ModernisationNotice (Review Beginning)
open ModernisationFollowUp (Announcement CalendarPolicy DeadlineWindow closeOfFollowingMonth observationOrder)
open AvoidanceGrounds (Moment Observation)
open TenantImprovementsAndPenalty (contractAt leaseType observedEvent)
open PerformanceBreach (Occurrence)

abbrev toleranceSource := "bgb.555d.1.1.tenant-must-tolerate-modernisation"
abbrev hardshipSource := "bgb.555d.2.1.unjustified-hardship-excludes-tolerance"
abbrev protectedPeopleSource := "bgb.555d.2.1.protected-tenant-family-or-household"
abbrev balanceSource := "bgb.555d.2.1.legally-relevant-interests"
abbrev rentExcludedSource := "bgb.555d.2.2.rent-increase-excluded-from-tolerance-balance"
abbrev costsExcludedSource := "bgb.555d.2.2.operating-costs-excluded-from-tolerance-balance"
abbrev rentReferralSource := "bgb.555d.2.2.financial-consideration-routed-to-section-559"
abbrev submissionSource := "bgb.555d.3.1.tenant-discloses-hardship-to-landlord"
abbrev deadlineSource := "bgb.555d.3.1.deadline-end-of-following-month"
abbrev textFormSource := "bgb.555d.3.1.hardship-disclosure-in-text-form"
abbrev triggerSource := "bgb.555d.3.2.compliant-announcement-starts-deadline"
abbrev lateSource := "bgb.555d.4.1.no-fault-obstruction-and-prompt-reasoned-disclosure"
abbrev absoluteSource := "bgb.555d.4.2.rent-hardship-disclosed-by-start-of-work"
abbrev hintSource := "bgb.555d.5.1.missing-hint-removes-form-and-time-requirements"
abbrev preservedCapSource := "bgb.555d.5.2.rent-hardship-cap-preserved-after-missing-hint"
abbrev expenseSource := "bgb.555d.6.1.corresponding-reimbursement-under-section-555a"
abbrev advanceSource := "bgb.555d.6.1.corresponding-advance-under-section-555a"
abbrev protectionSource := "bgb.555d.7.1.adverse-agreement-ineffective"

private def premise (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def gap (source label : String) : Guard := premise source label .unknown

inductive GroundKind where
  | tolerance | expectedRentIncrease | expectedOperatingCosts | unknown | disputed
  deriving BEq, Repr

def GroundKind.relatesToTolerance : GroundKind → Guard
  | .tolerance => premise hardshipSource "Der Umstand betrifft die Duldung der Arbeiten" .yes
  | .expectedRentIncrease => premise rentExcludedSource "Der Umstand kann in die Duldungsabwägung einfließen" .no
  | .expectedOperatingCosts => premise costsExcludedSource "Der Umstand kann in die Duldungsabwägung einfließen" .no
  | .unknown => gap hardshipSource "Der rechtlich geltend gemachte Härtegrund ist einem Prüfungsgegenstand zugeordnet"
  | .disputed => premise hardshipSource "Die Zuordnung des Härtegrundes zur Duldung ist streitig" .disputed

def GroundKind.relatesToRent : GroundKind → Guard
  | .expectedRentIncrease => premise rentReferralSource "Der Umstand betrifft die zu erwartende Mieterhöhung" .yes
  | .expectedOperatingCosts => premise rentReferralSource "Der Umstand betrifft die voraussichtlichen künftigen Betriebskosten" .yes
  | .tolerance => premise rentReferralSource "Der Umstand betrifft die Härte im Hinblick auf die Mieterhöhung" .no
  | .unknown => gap rentReferralSource "Eine Härte im Hinblick auf die Mieterhöhung ist für den konkreten Umstand geltend gemacht"
  | .disputed => premise rentReferralSource "Die Zuordnung des Härtegrundes zur Mieterhöhung ist streitig" .disputed

structure GroundRef where
  project : ProjectRef
  id : String
  person : String
  kind : GroundKind
  deriving BEq, Repr

inductive AffectedRole where
  | tenant
  | familyMember (isFamilyMemberOfTenant : Evidence)
  | householdMember (isMemberOfTenantsHousehold : Evidence)
  | unrelated | unknown | disputed
  deriving Repr

def AffectedRole.qualifies (role : AffectedRole) (g : GroundRef) (lease : LeaseContext) : Guard := .all [
  .check "Die von diesem Härtegrund betroffene Person ist bezeichnet" !g.person.isEmpty,
  match role with
  | .tenant => .check "Betroffen ist der Mieter des konkret bezeichneten Mietverhältnisses" (g.person == lease.key.tenant)
  | .familyMember isMember => .all [
      .check "Betroffen ist die benannte weitere Person" (g.person != lease.key.tenant),
      premise protectedPeopleSource "Die betroffene Person gehört zur Familie des Mieters" isMember]
  | .householdMember isMember => .all [
      .check "Betroffen ist die benannte weitere Person" (g.person != lease.key.tenant),
      premise protectedPeopleSource "Die betroffene Person gehört zum Haushalt des Mieters" isMember]
  | .unrelated => premise protectedPeopleSource "Die Person fällt in den geschützten Kreis" .no
  | .unknown => gap protectedPeopleSource "Stellung der betroffenen Person zum bezeichneten Mietverhältnis"
  | .disputed => premise protectedPeopleSource "Stellung der betroffenen Person ist streitig" .disputed]

structure Balance where
  landlordInterestsExamined : Evidence := .unknown
  otherTenantsInBuildingConsidered : Evidence := .unknown
  energySavingConsidered : Evidence := .unknown
  climateProtectionConsidered : Evidence := .unknown
  expectedIncreaseLeftOut : Evidence := .unknown
  futureOperatingCostsLeftOut : Evidence := .unknown
  hardshipUnjustifiedAfterBalance : Evidence := .unknown
  deriving Repr

private def substantiated (source label : String) (e : Evidence) : Guard :=
  premise source label (if e == .no then .unknown else e)

def Balance.methodDocumented (b : Balance) : Guard := .all [
  substantiated balanceSource "Berechtigte Interessen des Vermieters sind in der Duldungsabwägung beurteilt" b.landlordInterestsExamined,
  substantiated balanceSource "Berechtigte Interessen anderer Mieter in demselben Gebäude sind in der Duldungsabwägung beurteilt" b.otherTenantsInBuildingConsidered,
  substantiated balanceSource "Belange der Energieeinsparung sind in der Duldungsabwägung beurteilt" b.energySavingConsidered,
  substantiated balanceSource "Belange des Klimaschutzes sind in der Duldungsabwägung beurteilt" b.climateProtectionConsidered,
  substantiated rentExcludedSource "Die zu erwartende Mieterhöhung ist von der Duldungsabwägung ausgeschlossen" b.expectedIncreaseLeftOut,
  substantiated costsExcludedSource "Die künftig zu erwartenden Betriebskosten sind von der Duldungsabwägung ausgeschlossen" b.futureOperatingCostsLeftOut]

def Balance.cannotJustify (b : Balance) : Guard :=
  let method := b.methodDocumented
  if method.established then .all [method,
    premise hardshipSource "Die konkret festgestellte Härte ist auch bei rechtlicher Würdigung der einbezogenen Belange nicht zu rechtfertigen"
      b.hardshipUnjustifiedAfterBalance]
  else method

inductive AnnouncementHistory where
  | recorded (a : Announcement)
  | confirmedAbsent | unknown | disputed
  deriving Repr

def AnnouncementHistory.record? : AnnouncementHistory → Option Announcement
  | .recorded a => some a
  | _ => none

structure Dossier where
  review : Review
  announcement : AnnouncementHistory := .unknown
  calendar : CalendarPolicy := .unknown
  deriving Repr

def Dossier.noAnnouncement (d : Dossier) : Guard :=
  match d.announcement with
  | .confirmedAbsent => premise triggerSource "Das Fehlen einer Modernisierungsankündigung ist für diese Maßnahme ausdrücklich festgestellt" .yes
  | .recorded _ => premise triggerSource "Ein Fall ohne Modernisierungsankündigung ist hier festgestellt" .no
  | .unknown => gap triggerSource "Ob eine Modernisierungsankündigung vorliegt, ist festgestellt"
  | .disputed => premise triggerSource "Existenz der Ankündigung ist streitig" .disputed

def Dossier.compliantAnnouncement (d : Dossier) (lease : LeaseContext) : Guard :=
  match d.announcement with
  | .recorded a =>
    if a.original.measure.ref != d.review.measure.ref ||
        a.notice.ref.project != d.review.measure.ref.project ||
        !a.original.assessment.noLaterThan d.review.assessment then
      gap triggerSource "Die Ankündigungsprüfung bei Zugang betrifft dieselbe Maßnahme und ist zeitlich zugeordnet"
    else match a.originalPlansRelateToThisReceipt with
      | .yes => a.compliedAtReceipt d.review lease triggerSource
      | .disputed => premise triggerSource "Der für den Zugang maßgebliche Planstand ist streitig" .disputed
      | .no | .unknown => gap triggerSource "Der für diese Ankündigung beim Zugang maßgebliche Planstand ist belegt"
  | .confirmedAbsent => premise triggerSource "Eine fristauslösende Ankündigung liegt vor" .no
  | .unknown => gap triggerSource "Fristauslösende Ankündigung ist festgestellt"
  | .disputed => premise triggerSource "Fristauslösende Ankündigung ist streitig" .disputed

def Dossier.bothHints (d : Dossier) (lease : LeaseContext) : Guard :=
  match d.announcement with
  | .recorded a => .all [a.received d.review lease hintSource, a.notice.hardship.form, a.notice.hardship.timeLimit]
  | .confirmedAbsent => premise hintSource "Die mitzuteilenden Hinweise sind zugegangen" .no
  | .unknown => gap hintSource "Form- und Fristbelehrung in der bezeichneten Ankündigung sind belegt"
  | .disputed => premise hintSource "Form- und Fristbelehrung der Ankündigung sind streitig" .disputed

def Dossier.hintException (d : Dossier) (lease : LeaseContext) : Guard :=
  match d.announcement with
  | .recorded a => .all [a.received d.review lease hintSource, .deny (.all [a.notice.hardship.form, a.notice.hardship.timeLimit])]
  | .confirmedAbsent => premise hintSource "Die Ausnahme wegen fehlenden Hinweises in einer zugegangenen Ankündigung wird geprüft" .no
  | .unknown => gap hintSource "Inhalt oder Fehlen der Hinweise in der zugegangenen Modernisierungsankündigung ist belegt"
  | .disputed => premise hintSource "Inhalt oder Fehlen der Hinweise ist streitig" .disputed

def Dossier.ordinaryResponseWindow (d : Dossier) (lease : LeaseContext) : Guard :=
  .all [d.compliantAnnouncement lease, d.bothHints lease]

def Dossier.window? (d : Dossier) : Option DeadlineWindow := do
  let file ← d.announcement.record?
  let time ← file.notice.receipt.when?
  pure ⟨closeOfFollowingMonth time.day 1, d.calendar⟩

structure DelayExcuse where
  obstacleEnded : Observation := .unknown
  keptFromDeadlineWithoutOwnFault : Evidence := .unknown
  reasonsDisclosedInThisSubmission : Evidence := .unknown
  disclosedPromptlyAfterObstacle : Evidence := .unknown
  deriving Repr

structure Submission where
  ground : GroundRef
  document : String
  sender : String
  recipient : String
  received : Observation := .unknown
  legallyReceivedAsThisSubmission : Evidence := .unknown
  identifiesUnderlyingFactsOfThisHardship : Evidence := .unknown
  form : Form.DeclarationFacts := {}
  excuse : Option DelayExcuse := none
  deriving Repr

def Submission.boundAndReceived (s : Submission) (g : GroundRef) (d : Dossier) (lease : LeaseContext) : Guard := .all [
  d.review.inScope lease,
  .check "Mitteilung betrifft denselben bezeichneten Härtegrund, dieselbe Maßnahme und beide Vertragsparteien"
    (s.ground == g && g.project == d.review.measure.ref.project && !g.id.isEmpty && !s.document.isEmpty &&
      s.sender == lease.key.tenant && s.recipient == lease.key.landlord),
  s.received.seen d.review.assessment "Zeitpunkt des Zugangs der konkreten Härtemitteilung" [submissionSource],
  premise submissionSource "Zugang gerade der bezeichneten Mitteilung beim Vermieter rechtlich belegt"
    s.legallyReceivedAsThisSubmission,
  premise submissionSource "Die den konkreten Härtegrund tragenden Umstände sind in der Mitteilung bezeichnet"
    s.identifiesUnderlyingFactsOfThisHardship]

def Submission.textForm (s : Submission) : Guard := Form.textForm {declarations := .single s.form}

def Submission.withinOrdinaryWindow (s : Submission) (d : Dossier) (lease : LeaseContext) : Guard := .all [
  d.ordinaryResponseWindow lease,
  match d.window?, s.received with
  | some window, .occurred time => window.timely time deadlineSource
  | _, _ => gap deadlineSource "Zugangstage von Ankündigung und Härtemitteilung sind für die Kalenderrechnung bestimmt",
  s.textForm]

def Submission.lateExcused (s : Submission) (d : Dossier) (lease : LeaseContext) : Guard := .all [
  d.ordinaryResponseWindow lease,
  (match d.window?, s.received with
   | some window, .occurred time => window.elapsed time lateSource
   | _, _ => gap lateSource "Maßgeblicher Fristablauf vor dem tatsächlichen Zugang feststellbar"),
  (match s.excuse with
   | some excuse => .all [
       premise lateSource "Der Mieter konnte die Frist wegen des benannten Hindernisses ohne eigenes Verschulden nicht einhalten"
         excuse.keptFromDeadlineWithoutOwnFault,
       excuse.obstacleEnded.seen d.review.assessment "Wegfall des konkreten Hindernisses" [lateSource],
       observationOrder excuse.obstacleEnded s.received lateSource "Mitteilung ist nach Wegfall des Hindernisses zugegangen",
       premise lateSource "Die Gründe der Verzögerung sind in derselben Mitteilung bezeichnet" excuse.reasonsDisclosedInThisSubmission,
       premise lateSource "Die Mitteilung der Umstände und Gründe erfolgte unverzüglich" excuse.disclosedPromptlyAfterObstacle]
   | none => gap lateSource "Ein möglicher Entschuldigungsgrund nach dem Fristablauf ist geprüft"),
  s.textForm]

def Submission.beforeStart (s : Submission) (d : Dossier) : Guard :=
  match d.review.beginning with
  | .occurred start =>
    if start.noLaterThan d.review.assessment then
      observationOrder s.received (.occurred start) absoluteSource "Mitteilung ist spätestens bis zum tatsächlichen Beginn zugegangen"
    else gap absoluteSource "Der tatsächliche Arbeitsbeginn ist bis zum Prüfzeitpunkt belegt"
  | .projected _ notYetStarted => substantiated absoluteSource
      "Der Zugang liegt bis zum Prüfzeitpunkt, zu dem die Modernisierungsmaßnahme noch nicht begonnen hat" notYetStarted
  | .unknown => gap absoluteSource "Ob die Maßnahme vor dieser Mitteilung begonnen hatte, ist belegt"
  | .disputed => premise absoluteSource "Der Zeitpunkt des Beginns ist streitig" .disputed

def Submission.procedurallyConsidered (s : Submission) (g : GroundRef) (d : Dossier) (lease : LeaseContext) : Guard := .all [
  s.boundAndReceived g d lease,
  .any [s.withinOrdinaryWindow d lease, s.lateExcused d lease, d.hintException lease, d.noAnnouncement,
    .all [.deny (d.compliantAnnouncement lease), s.textForm]],
  .any [g.kind.relatesToTolerance, .all [g.kind.relatesToRent, s.beforeStart d]]]

structure HardshipClaim where
  ref : GroundRef
  affected : AffectedRole
  hardshipFromThisSpecificWork : Evidence := .unknown
  balance : Balance := {}
  submission : Option Submission := none
  explicitlyNoSubmission : Evidence := .unknown
  deriving Repr

def HardshipClaim.protectedPerson (h : HardshipClaim) (d : Dossier) (lease : LeaseContext) : Guard := .all [
  d.review.inScope lease,
  .check "Härte betrifft genau dieses Modernisierungsvorhaben" (h.ref.project == d.review.measure.ref.project && !h.ref.id.isEmpty),
  h.affected.qualifies h.ref lease]

def HardshipClaim.substantive (h : HardshipClaim) (d : Dossier) (lease : LeaseContext) : Guard := .all [
  h.protectedPerson d lease, h.ref.kind.relatesToTolerance,
  premise hardshipSource "Die Modernisierungsmaßnahme begründet für diese Person die konkret geltend gemachte Härte"
    h.hardshipFromThisSpecificWork,
  h.balance.cannotJustify]

private def disputedSubmission : Guard := premise submissionSource
  "Für diesen Härtegrund sind rechtlich zugeordneter Zugang und Ausbleiben einer Mitteilung zugleich belegt" .disputed

def HardshipClaim.receiptEstablished (h : HardshipClaim) (d : Dossier) (lease : LeaseContext) : Bool :=
  h.submission.any (fun s => (s.boundAndReceived h.ref d lease).established)

def HardshipClaim.procedure (h : HardshipClaim) (d : Dossier) (lease : LeaseContext) : Guard :=
  match h.submission with
  | some s =>
    if h.explicitlyNoSubmission == .yes && h.receiptEstablished d lease then disputedSubmission
    else s.procedurallyConsidered h.ref d lease
  | none =>
    match h.explicitlyNoSubmission with
    | .yes => premise submissionSource "Für diesen Härtegrund wurde keine Mitteilung gemacht" .no
    | .disputed => premise submissionSource "Mitteilung gerade dieses Härtegrundes ist streitig" .disputed
    | _ => gap submissionSource "Mitteilung gerade dieses Härtegrundes ist belegt"

def HardshipClaim.excludesTolerance (h : HardshipClaim) (d : Dossier) (lease : LeaseContext) : Guard :=
  .all [h.substantive d lease, h.procedure d lease]

def HardshipClaim.relatesToRentReview (h : HardshipClaim) (d : Dossier) (lease : LeaseContext) : Guard :=
  .all [d.review.inScope lease, .check "Die Kostenumstände betreffen dieses Vorhaben" (h.ref.project == d.review.measure.ref.project),
    h.ref.kind.relatesToRent]

def HardshipClaim.referredToRentReview (h : HardshipClaim) (d : Dossier) (lease : LeaseContext) : Guard :=
  .all [h.relatesToRentReview d lease, h.procedure d lease]

structure ToleranceReview where
  dossier : Dossier
  claims : List HardshipClaim
  allPotentiallyOperativeToleranceGroundsReviewed : Evidence := .unknown
  deriving Repr

def ToleranceReview.submissionDisputed (t : ToleranceReview) (ref : GroundRef) (lease : LeaseContext) : Bool :=
  t.claims.any (fun h => h.ref == ref && h.explicitlyNoSubmission == .yes) &&
  t.claims.any (fun h => h.ref == ref && h.receiptEstablished t.dossier lease)

def ToleranceReview.procedureFor (t : ToleranceReview) (h : HardshipClaim) (lease : LeaseContext) : Guard :=
  if t.submissionDisputed h.ref lease then disputedSubmission else h.procedure t.dossier lease

def ToleranceReview.excludesFor (t : ToleranceReview) (h : HardshipClaim) (lease : LeaseContext) : Guard :=
  .all [h.substantive t.dossier lease, t.procedureFor h lease]

def ToleranceReview.excludingHardship (t : ToleranceReview) (lease : LeaseContext) : Guard :=
  let more := match t.allPotentiallyOperativeToleranceGroundsReviewed with
    | .yes => premise hardshipSource "Weitere erhebliche Duldungshärtegründe liegen in der vollständigen Fallprüfung vor" .no
    | .disputed => premise hardshipSource "Vollständigkeit der geprüften Duldungshärtegründe ist streitig" .disputed
    | _ => gap hardshipSource "Weitere zum Prüfzeitpunkt rechtlich erhebliche Duldungshärtegründe sind geprüft"
  .any (t.claims.map (fun h => t.excludesFor h lease) ++ [more])

def ToleranceReview.owesTolerance (t : ToleranceReview) (lease : LeaseContext) : Guard := .all [
  t.dossier.review.inScope lease, .deny (t.excludingHardship lease)]

open Guard in
theorem establishedHardshipRefutesTolerance (t : ToleranceReview) (lease : LeaseContext)
    (exception : (t.excludingHardship lease).established = true) :
    (t.owesTolerance lease).established false = true := by
  simp [ToleranceReview.owesTolerance, all, deny, established, exception]

structure ProtectedClause where
  lease : LeaseRef
  id : String
  concluded : Occurrence
  legallyAgreed : Evidence := .unknown
  divergesFromThisSectionToTenantDisadvantage : Evidence := .unknown
  deriving Repr

def ProtectedClause.ineffective (p : ProtectedClause) (lease : LeaseContext) (asOf : Tick) : Guard := .all [
  contractAt lease asOf protectionSource, leaseType lease .housingOnly protectionSource,
  .check "Abrede und betroffene Vertragsparteien sind demselben Mietverhältnis zugeordnet" (p.lease == lease.key && !p.id.isEmpty),
  observedEvent p.concluded asOf protectionSource "Betroffene Vereinbarung als Ereignis belegt",
  premise protectionSource "Die konkrete nachteilige Abrede wurde vereinbart" p.legallyAgreed,
  premise protectionSource "Abweichung betrifft § 555d und gereicht dem Mieter zum Nachteil"
    p.divergesFromThisSectionToTenantDisadvantage]

def ProtectedClause.finding (p : ProtectedClause) (lease : LeaseContext) (asOf : Tick) : Branch String :=
  issue "555d-adverse-agreement-is-ineffective" [protectionSource] (p.lease.subject ++ " · " ++ p.id)
    "Die dem Mieter nachteilige Abrede ist nach § 555d Abs. 7 unwirksam." (p.ineffective lease asOf) asOf

private def forModernisation (e : Expense) (r : Review) (lease : LeaseContext) (atTime : Tick)
    (source : String) : Guard := .all [
  r.measure.qualifies lease, r.measure.ref.reviewWithinArchive lease atTime source,
  .check "Aufwendung ist der konkreten Modernisierung und beiden Vertragsparteien zugeordnet"
    (e.project == r.measure.ref.project && e.tenant == lease.key.tenant && e.landlord == lease.key.landlord && !e.id.isEmpty),
  premise source "Die konkrete Aufwendung ergibt sich aus der bezeichneten Modernisierungsmaßnahme" e.expenseCausedByThisWork,
  premise source "Aufwendung ist dem Mieter dafür notwendig auferlegt" e.tenantNecessarilyIncursThisExpense]

def reimbursement (a : Reimbursement) (r : Review) (lease : LeaseContext) : Guard := .all [
  forModernisation a.expense r lease a.reviewAt expenseSource,
  observedEvent a.incurred a.reviewAt expenseSource "Notwendige Aufwendung infolge der Modernisierung ist rechtlich angefallen"]

def advance (a : AdvanceRequest) (r : Review) (lease : LeaseContext) : Guard := .all [
  forModernisation a.expense r lease a.reviewAt advanceSource,
  .check "Das Vorschussverlangen stammt von diesem Mieter und richtet sich an seinen Vermieter"
    (a.issuedBy == lease.key.tenant && a.addressedTo == lease.key.landlord),
  observedEvent a.demand a.reviewAt advanceSource "Verlangen eines Vorschusses für diese Modernisierung beim Vermieter",
  premise advanceSource "Das Verlangen betrifft die zugeordnete notwendige Aufwendung" a.demandedForThisExpense,
  premise advanceSource "Die Aufwendung war im Zeitpunkt des Verlangens noch zu finanzieren" a.advanceFundingAtRequest]

def reimbursementFindings (a : Reimbursement) (r : Review) (lease : LeaseContext) : List (Branch String) :=
  let subject := r.measure.ref.subject ++ " · " ++ a.expense.id
  [issue "555d-reimburses-modernisation-expense" [expenseSource] subject
      "Die notwendige Aufwendung ist nach § 555a Abs. 3 in entsprechender Anwendung angemessen zu ersetzen."
      (reimbursement a r lease) a.reviewAt,
    issue "555d-quantified-modernisation-reimbursement" [expenseSource] subject
      "Der angemessene Teilbetrag der notwendigen Aufwendung ist belegt."
      (.all [reimbursement a r lease, a.amount.accounted expenseSource]) a.reviewAt]

def advanceFindings (a : AdvanceRequest) (r : Review) (lease : LeaseContext) : List (Branch String) :=
  let subject := r.measure.ref.subject ++ " · " ++ a.expense.id
  [issue "555d-modernisation-advance-on-demand" [advanceSource] subject
      "Das zugeordnete Verlangen begründet die entsprechende Vorschusspflicht."
      (advance a r lease) a.reviewAt,
    issue "555d-quantified-modernisation-advance" [advanceSource] subject
      "Der angemessene Betrag des Vorschusses ist belegt."
      (.all [advance a r lease, a.amount.accounted advanceSource]) a.reviewAt]

def ToleranceReview.findings (t : ToleranceReview) (lease : LeaseContext) : List (Branch String) :=
  let d := t.dossier
  let time := d.review.assessment.tick?.getD d.review.measure.ref.assessedAt
  let baseSubject := d.review.measure.ref.subject
  let make (id : String) (sources : List String) (label : String) (guard : Guard) : Branch String :=
    issue id sources baseSubject label guard time
  let base : List (Branch String) := [
    make "555d-default-tolerance-of-modernisation" [toleranceSource]
      "Diese Modernisierungsmaßnahme unterliegt der gesetzlichen Duldungsgrundregel." (d.review.inScope lease),
    make "555d-tolerance-after-hardship-review" [toleranceSource, hardshipSource]
      "Die Duldungspflicht besteht nach Prüfung der geltend zu machenden Härtegründe." (t.owesTolerance lease),
    make "555d-compliant-announcement-is-a-deadline-condition" [triggerSource]
      "Die gesetzlich erforderliche Ordnungsmäßigkeit der Ankündigung beim Zugang als Voraussetzung des Fristbeginns ist festgestellt."
      (d.compliantAnnouncement lease),
    make "555d-ordinary-deadline-applies" [deadlineSource, triggerSource]
      "Die reguläre Frist zur Härtemitteilung ist einschlägig." (d.ordinaryResponseWindow lease),
    make "555d-deficient-hardship-hint-waives-form-and-time" [hintSource]
      "Wegen des fehlenden Hinweises entfallen die regulären Form- und Fristanforderungen."
      (d.hintException lease)]
  base ++ t.claims.flatMap fun h =>
    let subject := baseSubject ++ " · " ++ h.ref.id ++ " · " ++ h.ref.person
    let one (id : String) (sources : List String) (label : String) (guard : Guard) : Branch String :=
      issue id sources subject label guard time
    let checkEconomicKind (source : String) (expected : GroundKind) : Guard := .all [
      d.review.inScope lease,
      match h.ref.kind with
      | .unknown => gap source "Wirtschaftlicher Gegenstand dieses Härteeinwands ist geklärt"
      | .disputed => premise source "Wirtschaftlicher Gegenstand dieses Härteeinwands ist streitig" .disputed
      | other => .check "Genau der bezeichnete wirtschaftliche Umstand wird ohne Duldungsabwägung geprüft" (other == expected)]
    let claim := [
      one "555d-protected-person-in-duldung-review" [protectedPeopleSource]
        "Die benannte Person gehört zum geschützten Kreis für die Duldungsprüfung." (h.protectedPerson d lease),
      one "555d-statutory-balancing-factors-documented" [balanceSource]
        "Die für die Duldung maßgeblichen Interessen und Belange sind in dieser Abwägung beurteilt."
        (.all [h.protectedPerson d lease, h.ref.kind.relatesToTolerance, h.balance.methodDocumented]),
      one "555d-procedurally-operative-hardship-excludes-tolerance" [hardshipSource]
        "Dieser zu berücksichtigende Härtegrund schließt die Verpflichtung zur Duldung aus."
        (t.excludesFor h lease),
      one "555d-rent-increase-kept-out-of-tolerance-review" [rentExcludedSource]
        "Die erwartete Mieterhöhung bleibt bei der Duldungsabwägung außer Betracht."
        (checkEconomicKind rentExcludedSource .expectedRentIncrease),
      one "555d-operating-costs-kept-out-of-tolerance-review" [costsExcludedSource]
        "Die voraussichtlichen künftigen Betriebskosten bleiben bei der Duldungsabwägung außer Betracht."
        (checkEconomicKind costsExcludedSource .expectedOperatingCosts),
      one "555d-economic-hardship-carried-to-rent-review" [rentReferralSource]
        "Der mitgeteilte wirtschaftliche Umstand gehört zur gesonderten Erhöhungsprüfung nach § 559 Abs. 4 und 5."
        (.all [h.relatesToRentReview d lease, t.procedureFor h lease])]
    let filed := one "555d-procedural-hardship-submission" [submissionSource]
      "Die konkret bezeichneten Härteumstände sind nach dem maßgeblichen Verfahren mitgeteilt."
      (t.procedureFor h lease)
    match h.submission with
    | none => filed :: claim
    | some s =>
      let bound := if t.submissionDisputed h.ref lease then disputedSubmission else s.boundAndReceived h.ref d lease
      filed :: claim ++ [
        one "555d-hardship-text-form-and-ordinary-time-met" [deadlineSource, textFormSource]
          "Die bestimmte Härtemitteilung wahrt die reguläre Form und die Frist bis zum Folgemonatsende."
          (.all [bound, s.withinOrdinaryWindow d lease]),
        one "555d-excused-late-hardship-submission" [lateSource]
          "Die verspätete Mitteilung ist mit unverschuldeter Verhinderung und unverzüglicher Textmitteilung samt Gründen entschuldigt."
          (.all [bound, s.lateExcused d lease]),
        one "555d-economic-hardship-start-boundary-met" [absoluteSource]
          "Der Erhöhungshärtegrund ist spätestens bei Beginn der Modernisierungsmaßnahme mitgeteilt."
          (.all [bound, h.ref.kind.relatesToRent, s.beforeStart d]),
        one "555d-start-boundary-preserved-without-hints" [preservedCapSource]
          "Bei fehlendem Hinweis wahrt die wirtschaftliche Härtemitteilung die weiterhin maßgebliche Grenze des Arbeitsbeginns."
          (.all [bound, d.hintException lease, h.ref.kind.relatesToRent, s.beforeStart d])]

namespace Examples

open Std.Time
open ModernisationNotice (Notice NoticeRef)
open MaintenanceAndModernisation (Modernisation)

private def date (month : Month.Ordinal) (day : Day.Ordinal) : Deadlines.Date :=
  PlainDate.ofYearMonthDayClip 2027 month day
private def time (month : Month.Ordinal) (day : Day.Ordinal) (seconds : Fin 86400 := 0) : Moment :=
  ⟨date month day, seconds⟩
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def key : LeaseRef := ⟨"Vertrag H13", "Wohnung Y74", "Gül", "Elis"⟩
private def historic := tick (time 1 4)
private def horizon := tick (time 8 1)
private def lease : LeaseContext := ⟨key, ⟨"Mietvertrag H13 geschlossen",historic,.yes⟩,
  ⟨historic,none,horizon,.yes⟩, horizon, .residential,.yes,.yes,.yes⟩
private def business := {lease with kind := .nonResidentialRooms}
private def project : ProjectRef := ⟨key,"Fenster F7 austauschen"⟩
private def measure : Modernisation := {
  ref := ⟨project, historic⟩
  structuralAlteration := .yes
  sustainablySavesFinalEnergyForThisProperty := .yes}
private def initial : Review := ⟨measure,time 2 4,.projected (.found (date 5 1)) .yes,.no,.no,.ordinary559,.no⟩
private def current := {initial with assessment := time 6 3, beginning := .occurred (time 5 1 8000)}
private def record : NoticeRef := ⟨project,"Ankündigung M13",key.landlord,key.tenant⟩
private def text : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes }
private def message : Notice := ⟨record,.occurred (time 1 31),.yes,text,
  ⟨.yes,.yes,.day (date 5 1),.yes,.yes,.found 7000,.yes,.yes,.no⟩,⟨.yes,.yes⟩⟩
private def dossier : Dossier := ⟨current,.recorded ⟨message,initial,.yes,.yes⟩,
  .section193 (some "Augusten") [⟨date 3 1,"Augusten",.no⟩]⟩
private def noFormHint : Dossier := {dossier with
  announcement := .recorded ⟨{message with hardship := ⟨.no,.yes⟩},initial,.yes,.yes⟩}
private def noTimeHint : Dossier := {dossier with
  announcement := .recorded ⟨{message with hardship := ⟨.yes,.no⟩},initial,.yes,.yes⟩}
private def defective : Dossier := {dossier with
  announcement := .recorded ⟨{message with content := {message.content with expectedDurationLegallyStated := .no}},initial,.yes,.yes⟩}
private def factKey : GroundRef := ⟨project,"Zeitweilige Staubbelastung H2","Mara",.tolerance⟩
private def rentKey : GroundRef := ⟨project,"Belegte erwartete Mieterhöhung H8",key.tenant,.expectedRentIncrease⟩
private def costsKey : GroundRef := ⟨project,"Belegte erwartete Betriebskosten H9",key.tenant,.expectedOperatingCosts⟩
private def filing : Submission := ⟨factKey,"Mitteilung T7",key.tenant,key.landlord,.occurred (time 3 1 80000),.yes,.yes,text,none⟩
private def excuse : DelayExcuse := ⟨.occurred (time 3 2 30000),.yes,.yes,.yes⟩
private def late := {filing with received := .occurred (time 3 3 7000), excuse := some excuse}
private def oral := {late with form := {text with declarationOnMedium := .no}}
private def weighing : Balance := ⟨.yes,.yes,.yes,.yes,.yes,.yes,.yes⟩
private def family : HardshipClaim := ⟨factKey,.familyMember .yes,.yes,weighing,some filing,.no⟩
private def household := {family with affected := .householdMember .yes}
private def tenantHardship : HardshipClaim :=
  let affected := {factKey with person := key.tenant}
  {family with ref := affected, affected := .tenant, submission := some {filing with ground := affected}}
private def costs : HardshipClaim := ⟨costsKey,.tenant,.yes,weighing,some {filing with ground := costsKey},.no⟩
private def rent : HardshipClaim := ⟨rentKey,.tenant,.yes,weighing,some {filing with ground := rentKey},.no⟩
private def earlyAdvice := {rent with submission := some {oral with ground := rentKey, received := .occurred (time 4 30)}}
private def lateAdvice := {earlyAdvice with submission := some {oral with ground := rentKey, received := .occurred (time 5 1 9000)}}
private def thisTime := tick current.assessment
private def review : ToleranceReview := ⟨dossier,[family],.yes⟩
private def deniedFiling := {family with submission := none, explicitlyNoSubmission := .yes}
private def disagreement := {review with claims := [family,deniedFiling]}
private def clause : ProtectedClause := ⟨key,"Duldung trotz Härte",lease.formation,.yes,.yes⟩
private def expense : Expense := ⟨project,"Schutzvorrichtung M5",key.tenant,key.landlord,.yes,.yes⟩
private def costAmount : MaintenanceAndModernisation.ExpenseAmount := ⟨.found 7800,.found 6800,.yes⟩
private def repayment : Reimbursement := ⟨expense,⟨"Aufwendung entstanden",tick (time 4 5),.yes⟩,thisTime,costAmount⟩
private def paymentOnAccount : AdvanceRequest :=
  ⟨expense,⟨"Vorschuss verlangt",tick (time 3 15),.yes⟩,key.tenant,key.landlord,thisTime,.yes,.yes,costAmount⟩
private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

theorem documented_household_or_family_hardship_displaces_duty_without_assuming_complete_knowledge :
    (family.excludesTolerance dossier lease).established && (household.excludesTolerance dossier lease).established &&
    (tenantHardship.excludesTolerance dossier lease).established &&
    (review.owesTolerance lease).established false &&
    ({review with allPotentiallyOperativeToleranceGroundsReviewed := .unknown}.owesTolerance lease).established false &&
    ({review with claims := [{family with affected := .unrelated}]}.owesTolerance lease).established &&
    undecided ({review with claims := [], allPotentiallyOperativeToleranceGroundsReviewed := .unknown}.owesTolerance lease) &&
    undecided ({review with claims := [{family with balance := {weighing with climateProtectionConsidered := .no}}]}.owesTolerance lease) := by decide

theorem contradiction_is_local_to_the_same_hardship_ground :
    (disagreement.submissionDisputed factKey lease) &&
    undecided (disagreement.owesTolerance lease) &&
    undecided ({disagreement with claims := [deniedFiling,family]}.excludingHardship lease) &&
    (disagreement.procedureFor family lease).gaps.any (·.evidence == .disputed) &&
    !((disagreement.findings lease).any (fun b => b.id == "555d-procedural-hardship-submission" && b.supported)) &&
    ({disagreement with claims := [family,deniedFiling,tenantHardship]}.excludingHardship lease).established &&
    ({disagreement with claims := [family,deniedFiling,tenantHardship]}.owesTolerance lease).established false := by decide

theorem economic_grounds_have_a_separate_route_and_cannot_reenter_the_tolerance_balance :
    (rent.referredToRentReview dossier lease).established && (costs.referredToRentReview dossier lease).established &&
    ({review with claims := [rent,costs]}.owesTolerance lease).established &&
    undecided ({family with balance := {weighing with expectedIncreaseLeftOut := .no}}.substantive dossier lease) &&
    undecided ({family with balance := {weighing with futureOperatingCostsLeftOut := .no}}.substantive dossier lease) := by decide

theorem notice_quality_controls_clock_in_the_historical_record :
    (dossier.compliantAnnouncement lease).established && (filing.withinOrdinaryWindow dossier lease).established &&
    (defective.compliantAnnouncement lease).established false &&
    (late.procedurallyConsidered factKey defective lease).established &&
    undecided (late.procedurallyConsidered factKey {dossier with announcement := .unknown} lease) &&
    (oral.procedurallyConsidered factKey {dossier with announcement := .confirmedAbsent} lease).established &&
    let actualEarly := {dossier with review := {current with beginning := .occurred (time 4 29)}}
    (message.complies actualEarly.review lease).established false &&
    (actualEarly.compliantAnnouncement lease).established := by decide

theorem excused_delay_requires_causation_reasons_promptness_and_text_form :
    (late.lateExcused dossier lease).established && (late.procedurallyConsidered factKey dossier lease).established &&
    ({late with excuse := some {excuse with keptFromDeadlineWithoutOwnFault := .no}}.procedurallyConsidered factKey dossier lease).established false &&
    ({late with excuse := some {excuse with reasonsDisclosedInThisSubmission := .no}}.procedurallyConsidered factKey dossier lease).established false &&
    ({late with excuse := some {excuse with disclosedPromptlyAfterObstacle := .no}}.lateExcused dossier lease).established false &&
    (oral.procedurallyConsidered factKey dossier lease).established false &&
    undecided ({late with excuse := none}.procedurallyConsidered factKey dossier lease) := by decide

theorem missing_either_hint_waives_ordinary_requirements_but_preserves_the_economic_cap :
    (oral.procedurallyConsidered factKey noFormHint lease).established &&
    (oral.procedurallyConsidered factKey noTimeHint lease).established &&
    (earlyAdvice.referredToRentReview noFormHint lease).established &&
    (lateAdvice.referredToRentReview noFormHint lease).established false &&
    undecided (lateAdvice.referredToRentReview {noFormHint with review := {current with beginning := .unknown}} lease) &&
    undecided (earlyAdvice.referredToRentReview {noFormHint with review := {current with beginning := .projected .unknown .no}} lease) &&
    undecided ({family with submission := some oral, explicitlyNoSubmission := .yes}.procedure noFormHint lease) := by decide

theorem corresponding_expenses_use_the_modernisation_and_protection_has_only_its_own_scope :
    (reimbursement repayment current lease).established && (advance paymentOnAccount current lease).established &&
    (reimbursement {repayment with expense := {expense with expenseCausedByThisWork := .no}} current lease).established false &&
    (advance {paymentOnAccount with advanceFundingAtRequest := .no} current lease).established false &&
    (reimbursement repayment current business).established &&
    (clause.ineffective lease thisTime).established && (clause.ineffective business thisTime).established false := by decide

private def caseOf (id description : String) (findings : List (Branch String)) : PackageCase :=
  {id, description, asOf := some thisTime, findings,
   issues := ["Die persönliche Abwägung, rechtlicher Zugang, Unverzüglichkeit und Vollständigkeit des Aktenstands sind ausdrücklich belegte Merkmale.",
      "Die Erhöhungsprüfung nach § 559 Abs. 4 und 5 und dortige Ausnahmen sind gesonderte Anschlussfragen."]}

def cases : List PackageCase := [
  caseOf "MHA-555D-FAMILIENHAERTE" "Das Familienmitglied ist unzumutbar betroffen. Form, Frist und Abwägung sind belegt."
    (review.findings lease),
  caseOf "MHA-555D-HAUSHALTSHAERTE" "Die benannte Person ist Mitglied des Haushalts. Die Härte ist bei zutreffender Abwägung unzumutbar."
    ({review with claims := [household]}.findings lease),
  caseOf "MHA-555D-MIETERHAERTE" "Die baubedingte Härte ist für den Mieter selbst auch nach Würdigung der gesetzlichen Belange unzumutbar."
    ({review with claims := [tenantHardship]}.findings lease),
  caseOf "MHA-555D-ABWAEGUNG-OFFEN" "Klimaschutzbelange wurden bei der Abwägung bislang nicht beurteilt."
    ({review with claims := [{family with balance := {weighing with climateProtectionConsidered := .no}}]}.findings lease),
  caseOf "MHA-555D-STAND-OFFEN" "Ob weitere Härtegründe bestehen, ist bei der Prüfung offen."
    ({review with claims := [], allPotentiallyOperativeToleranceGroundsReviewed := .unknown}.findings lease),
  caseOf "MHA-555D-WIDERSPRUCH-ZUR-MITTEILUNG" "Zugang und Ausbleiben sind für denselben Härtegrund zugleich belegt."
    (disagreement.findings lease),
  caseOf "MHA-555D-ANDERE-HAERTE-TROTZ-WIDERSPRUCH" "Die Mitteilung eines Härtegrundes ist widersprüchlich belegt. Daneben ist ein rechtlich erheblicher persönlicher Härtegrund des Mieters festgestellt und vollständig mitgeteilt."
    ({disagreement with claims := [family,deniedFiling,tenantHardship]}.findings lease),
  caseOf "MHA-555D-WIRTSCHAFTLICHE-GRUENDE" "Erwartete Erhöhung und Betriebskosten sind fristgerecht mitgeteilt. Sie gehören zur Erhöhungsprüfung."
    ({review with claims := [rent,costs]}.findings lease),
  caseOf "MHA-555D-ANKUENDIGUNG-MANGELHAFT" "Eine Ankündigung ohne erforderliche Angabe zur voraussichtlichen Dauer ist zugegangen. Die Fristvoraussetzung bleibt unerfüllt."
    ({review with dossier := defective, claims := [{family with submission := some late}]}.findings lease),
  caseOf "MHA-555D-UNVERSCHULDET-VERSPAETET" "Die versäumte Frist, das unverschuldete Hindernis und die unverzügliche begründete Textmitteilung sind belegt."
    ({review with claims := [{family with submission := some late}]}.findings lease),
  caseOf "MHA-555D-VERSPAETUNG-OHNE-GRUENDE" "Die verspätete Textmitteilung nennt keine Gründe zur Verspätung."
    ({review with claims := [{family with submission := some {late with excuse := some {excuse with reasonsDisclosedInThisSubmission := .no}}}]}.findings lease),
  caseOf "MHA-555D-FORMHINWEIS-FEHLT" "Der Formhinweis fehlt. Die nach Ablauf der regulären Frist mündlich mitgeteilte persönliche Härte bleibt zu berücksichtigen."
    ({review with dossier := noFormHint, claims := [{family with submission := some oral}]}.findings lease),
  caseOf "MHA-555D-WIRTSCHAFTLICH-VOR-ARBEITSBEGINN" "Der Formhinweis fehlt. Die wirtschaftliche Härte wird vor dem Arbeitseinsatz mündlich mitgeteilt."
    ({review with dossier := noFormHint, claims := [earlyAdvice]}.findings lease),
  caseOf "MHA-555D-WIRTSCHAFTLICH-NACH-ARBEITSBEGINN" "Der Formhinweis fehlt. Die wirtschaftliche Härte wird erst nach dem tatsächlichen Arbeitseinsatz mitgeteilt."
    ({review with dossier := noFormHint, claims := [lateAdvice]}.findings lease),
  caseOf "MHA-555D-ERSATZ" "Die notwendige Aufwendung ist der Modernisierung zugeordnet und entstand zu belegtem Zeitpunkt."
    (reimbursementFindings repayment current lease),
  caseOf "MHA-555D-VORSCHUSS" "Der Mieter verlangt einen Vorschuss für die notwendige Modernisierungsaufwendung."
    (advanceFindings paymentOnAccount current lease),
  caseOf "MHA-555D-ABREDE-WOHNRAUM" "Nachteilige Abrede über eine Duldung trotz Härte im Wohnraummietverhältnis."
    [clause.finding lease thisTime],
  caseOf "MHA-555D-ABREDE-GEWERBE" "Geprüft ist dieselbe Abrede im Gewerberaum anhand des § 555d Abs. 7."
    [clause.finding business thisTime]]

end Examples

def package : Package where
  id := "modernisation-hardship"
  title := "Duldung, Härtemitteilung und Aufwendungsersatz bei Modernisierung (§ 555d BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.ModernisationHardship
