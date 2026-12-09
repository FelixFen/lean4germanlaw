import GermanLegalLean.Statutes.BGB.AdultCareDutiesAndWishes

namespace GermanLegalLean.BGB.AdultCareLiability

open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareDutiesAndWishes (Matter)
open KinshipAndParentage (Event)

private def liabilityId := "bgb.1826.1.1.care-duty-damage"
private def defenseId := "bgb.1826.1.2.not-responsible-for-breach-defense"
private def jointId := "bgb.1826.2.1.concurrent-joint-and-several-liability"
private def associationId := "bgb.1826.3.1.appointed-association-attribution"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def noLater (source label : String) (earlier later : Option Tick) : Guard :=
  match earlier, later with
  | some a, some b => .check label (a ≤ b)
  | _, _ => gap source label

structure LossKey where
  person : String
  id : String
  interest : String
  deriving BEq, Repr

structure Loss where
  key : LossKey
  occurred : Event := {}
  asOf : Tick
  deriving Repr

def Loss.recorded (f : Loss) (source : String) : Guard := .all [
  .check "Geschädigte betreute Person, Einzelschaden und betroffenes Interesse sind bezeichnet"
    (!f.key.person.isEmpty && !f.key.id.isEmpty && !f.key.interest.isEmpty),
  f.occurred.byCutoff source "Der bezeichnete Schaden ist tatsächlich entstanden" f.asOf]

inductive DutyBasis where
  | assigned (matter : Matter)
  | generalOfficeDuty (history : AdultCareAppointment.Scope.Facts) (appliesToExactDuty : Evidence)
  deriving Repr

def DutyBasis.office : DutyBasis → AdultCareAppointment.Scope.Facts
  | .assigned matter => matter.office
  | .generalOfficeDuty history _ => history

def DutyBasis.applies (b : DutyBasis) (duty source : String) : Guard :=
  match b with
  | .assigned matter => .all [matter.covered source,
      .check "Der historische Aufgabenbefund betrifft genau die verletzte Betreuungspflicht" (matter.question == duty)]
  | .generalOfficeDuty history qualifying => .all [history.active source,
      fact source "Die bezeichnete allgemeine Pflicht trifft gerade dieses Amt am Verhaltenszeitpunkt" qualifying]

structure DutyIncident where
  damage : Loss
  holder : String
  duty : String
  conduct : CaseEvent := {}
  officeAtConduct : Option DutyBasis := none
  deriving Repr

def DutyIncident.historicalCapacity (f : DutyIncident) (source : String) : Guard :=
  let label := "Der historische Amtsbefund betrifft genau den bestellten Betreuer, dieselbe betreute Person, den Vorgang und Zeitpunkt"
  match f.officeAtConduct with
  | some basis =>
    let o := basis.office.order
    if o.context.docket == f.conduct.docket && o.context.person == f.damage.key.person &&
      o.holder == f.holder && f.conduct.event.time == some o.context.asOf then
      .all [fact source label .yes, basis.applies f.duty source]
    else gap source label
  | none => gap source label

/-- Bei einem Unterlassen ist der Zeitpunkt der rechtlich bestimmten Pflichtverletzung als Fallbeleg zuzuordnen. -/
def DutyIncident.conductRecorded (f : DutyIncident) (actor source : String) : Guard := .all [
  f.damage.recorded source,
  .check "Betreuer und genau untersuchte Pflicht sind bezeichnet" (!f.holder.isEmpty && !f.duty.isEmpty),
  f.conduct.forSubject ⟨f.conduct.docket, f.damage.key.person, f.damage.asOf⟩ actor f.duty source
    "Das für diese Amtspflicht untersuchte Handeln oder Unterlassen ist rechtlich und zeitlich festgestellt" f.damage.asOf,
  f.historicalCapacity source,
  noLater source "Die zugeordnete Pflichtverletzung liegt zeitlich spätestens beim Schadenseintritt"
    f.conduct.event.time f.damage.occurred.time]

structure BreachKey where
  person : String
  appointmentDocket : String
  holder : String
  actor : String
  duty : String
  eventId : String
  conductAt : Option Tick
  loss : LossKey
  occurredAt : Option Tick
  deriving BEq, Repr

def DutyIncident.key (f : DutyIncident) : BreachKey := ⟨f.damage.key.person, f.conduct.docket,
  f.holder, f.conduct.actor, f.duty, f.conduct.eventId, f.conduct.event.time,
  f.damage.key, f.damage.occurred.time⟩

structure CausalFinding where
  key : BreachKey
  dutyBreach : Evidence := .unknown
  causedLoss : Evidence := .unknown
  deriving Repr

def CausalFinding.forIncident (f : CausalFinding) (d : DutyIncident) (source : String) : Guard :=
  if f.key == d.key then .all [
    fact source "Das bezeichnete Verhalten verletzt die diesem Betreuten geschuldete konkrete Amtspflicht" f.dutyBreach,
    fact source "Genau diese Pflichtverletzung hat gerade den benannten Schaden verursacht" f.causedLoss]
  else gap source "Befund zu Pflichtverletzung und Ursächlichkeit ist demselben Vorgang und Schaden zugeordnet"

inductive Responsibility where
  | responsible | exonerated | defenseFailedAfterReview | unknown | disputed
  deriving BEq, Repr

structure DefenseFinding where
  key : BreachKey
  assessedAt : Tick
  result : Responsibility := .unknown
  deriving Repr

def DefenseFinding.exculpates (f : DefenseFinding) (d : DutyIncident) : Guard :=
  if f.key != d.key || f.assessedAt != d.damage.asOf then
    gap defenseId "Befund zum Vertretenmüssen betrifft dieselbe Pflichtverletzung und den bewerteten Verfahrensstand"
  else match f.result with
  | .responsible => fact defenseId "Rechtlich festgestelltes Nichtvertretenmüssen dieser Pflichtverletzung" .no
  | .exonerated => fact defenseId "Rechtlich festgestelltes Nichtvertretenmüssen dieser Pflichtverletzung" .yes
  | .defenseFailedAfterReview => fact defenseId "Ein Nichtvertretenmüssen wurde im maßgeblichen Prüfstand nicht nachgewiesen" .no
  | .unknown => gap defenseId "Vertretenmüssen oder Ergebnis einer abgeschlossenen Entlastungsprüfung ist rechtlich bestimmt"
  | .disputed => fact defenseId "Vertretenmüssen der konkreten Pflichtverletzung ist streitig" .disputed

structure PersonalClaim where
  incident : DutyIncident
  causation : CausalFinding
  defense : Option DefenseFinding := none
  deriving Repr

def PersonalClaim.damageFromDutyBreach (f : PersonalClaim) : Guard := .all [
  f.incident.conductRecorded f.incident.holder liabilityId, f.causation.forIncident f.incident liabilityId]

def PersonalClaim.exoneration (f : PersonalClaim) : Guard :=
  match f.defense with
  | some determination => determination.exculpates f.incident
  | none => gap defenseId "Entlastung ist für dieselbe Pflichtverletzung rechtlich geprüft"

def PersonalClaim.liable (f : PersonalClaim) : Guard :=
  .all [f.damageFromDutyBreach, .deny f.exoneration]

def PersonalClaim.exempt (f : PersonalClaim) : Guard := .all [f.damageFromDutyBreach, f.exoneration]

inductive AppointmentKind where
  | association (association : String)
  | personal (person : String)
  | other | unknown | disputed
  deriving Repr

inductive AssociationRole where
  | member | employee | other | unknown | disputed
  deriving Repr

def AssociationRole.qualifies (role : AssociationRole) : Guard := fact associationId
  "Die handelnde Person war bei genau diesem bestellten Verein Mitglied oder Mitarbeiter"
  (match role with
   | .member | .employee => .yes
   | .other => .no | .unknown => .unknown | .disputed => .disputed)

structure AttributionFinding where
  key : BreachKey
  association : String
  employeeOrMember : String
  appointmentKind : AppointmentKind := .unknown
  roleAtConduct : AssociationRole := .unknown
  functionsAttributedAsConstitutionalRepresentative : Evidence := .unknown
  personalFault : Evidence := .unknown
  deriving Repr

def AttributionFinding.qualifies (f : AttributionFinding) (d : DutyIncident) : Guard :=
  if f.key != d.key then gap associationId "Zurechnungsbefund betrifft dieselbe Pflicht, denselben Vorgang und Schaden"
  else .all [
    (match f.appointmentKind with
     | .association name => .check "Verein selbst ist als Betreuer benannt" (!name.isEmpty && name == d.holder && name == f.association)
     | .personal _ | .other => .bottom
     | .unknown => gap associationId "Der Betreuungsverein selbst ist als Betreuer bestellt"
     | .disputed => fact associationId "Bestellung des Betreuungsvereins selbst ist streitig" .disputed),
    .check "Das benannte Mitglied oder der Mitarbeiter handelt im geprüften Vorgang"
      (!f.employeeOrMember.isEmpty && f.employeeOrMember == d.conduct.actor && f.employeeOrMember != f.association),
    f.roleAtConduct.qualifies,
    fact associationId "Das Verhalten ist nach den Voraussetzungen der organschaftlichen Zurechnung dem Verein zugeordnet"
      f.functionsAttributedAsConstitutionalRepresentative,
    fact associationId "Verschulden des handelnden Mitglieds oder Mitarbeiters für diese Pflichtverletzung ist belegt" f.personalFault]

structure AssociationClaim where
  incident : DutyIncident
  causation : CausalFinding
  attribution : AttributionFinding
  deriving Repr

def AssociationClaim.liable (f : AssociationClaim) : Guard := .all [
  f.incident.conductRecorded f.attribution.employeeOrMember associationId,
  f.causation.forIncident f.incident associationId, f.attribution.qualifies f.incident]

inductive Claim where
  | personal (facts : PersonalClaim)
  | association (facts : AssociationClaim)
  deriving Repr

def Claim.incident : Claim → DutyIncident
  | .personal f => f.incident
  | .association f => f.incident

def Claim.liable : Claim → Guard
  | .personal f => f.liable
  | .association f => f.liable

structure JointClaim where
  first : Claim
  second : Claim
  concurrenceForSameLoss : Evidence := .unknown
  deriving Repr

def JointClaim.jointAndSeveral (f : JointClaim) : Guard :=
  let a := f.first.incident
  let b := f.second.incident
  .all [
    .check "Mehrere verschiedene Betreuer werden für denselben Schaden derselben Person im selben Prüfstand betrachtet"
      (a.holder != b.holder && a.damage.key == b.damage.key && a.damage.asOf == b.damage.asOf),
    (match a.damage.occurred.time, b.damage.occurred.time with
     | some x, some y => .check "Schadensereignis derselben Forderung ist zeitlich identisch" (x == y)
     | _, _ => gap jointId "Schadensereignis ist in beiden Haftungsprüfungen zeitlich bestimmt"),
    f.first.liable, f.second.liable,
    fact jointId "Die Verantwortlichkeiten bestehen für den deckungsgleichen Schaden nebeneinander" f.concurrenceForSameLoss]

private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"adult-care-liability-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

def PersonalClaim.findings (f : PersonalClaim) : List (Branch String) := [
  branch f.incident.damage.key.id "caused-duty-damage" [liabilityId]
    "Der Schaden des Betreuten geht auf die konkrete rechtswidrige Amtspflichtverletzung zurück."
    f.damageFromDutyBreach f.incident.damage.occurred.time,
  branch f.incident.damage.key.id "personal-liability" [liabilityId, defenseId]
    "Der Betreuer ist dem Betreuten für genau diesen Schaden verantwortlich."
    f.liable f.incident.damage.occurred.time,
  branch f.incident.damage.key.id "exoneration" [defenseId]
    "Die Haftung aus dieser Pflichtverletzung entfällt wegen festgestellten Nichtvertretenmüssens."
    f.exempt (f.defense.map (·.assessedAt))]

def AssociationClaim.findings (f : AssociationClaim) : List (Branch String) := [
  branch f.incident.damage.key.id "association-attribution" [associationId]
    "Der selbst bestellte Betreuungsverein haftet für die konkret zugeordnete schuldhafte Pflichtverletzung seines Mitglieds oder Mitarbeiters."
    f.liable f.incident.damage.occurred.time]

def JointClaim.findings (f : JointClaim) : List (Branch String) := [
  branch f.first.incident.damage.key.id "joint-and-several-liability" [jointId]
    "Die bezeichneten Betreuer haften nebeneinander für den deckungsgleichen Schaden als Gesamtschuldner."
    f.jointAndSeveral]

namespace Examples

private def context : CaseRef := ⟨"Betreuungsakte B12", "Robin", 45⟩
private def court := "Betreuungsgericht B"
private def duty := "Sicherung des bezeichneten Anspruchs F4"
private def area : Area := .ordinary "Vermögensangelegenheiten V1"
private def event (name actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨context.docket, context.person, name, actor, recipient, subject, Event.known time, .yes⟩
private def matter (holder : String) : Matter :=
  let order : AdultCareAppointment.CourtOrder := {
    context := context, court := court, reference := "Bestellung " ++ holder, holder := holder,
    issued := event ("Erlass " ++ holder) court "Akte" ("Bestellung " ++ holder) 13,
    appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event ("Bekanntgabe " ++ holder) court holder ("Bestellung " ++ holder) 17) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := order, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ context with asOf := 13 }, court, order.reference, order.issued.eventId, some 43, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨office, area, duty, "", .yes⟩
private def loss : Loss := ⟨⟨context.person, "Schaden S2", "Bestimmter Anspruch F4"⟩, Event.known 62, 120⟩
private def incident (holder actor : String) : DutyIncident := ⟨loss, holder, duty,
  event ("Versäumte Handlung " ++ actor) actor "Dritter" duty 45, some (.assigned (matter holder))⟩
private def personalFrom (i : DutyIncident) (r : Responsibility) : PersonalClaim :=
  ⟨i, ⟨i.key, .yes, .yes⟩, some ⟨i.key, i.damage.asOf, r⟩⟩
private def first := personalFrom (incident "Mika" "Mika") .responsible
private def second := personalFrom (incident "Jo" "Jo") .defenseFailedAfterReview
private def exonerated := personalFrom first.incident .exonerated
private def noDefense : PersonalClaim := { first with defense := none }
private def noHistory := personalFrom { first.incident with officeAtConduct := none } .responsible
private def noCause : PersonalClaim := { first with causation := { first.causation with causedLoss := .no } }
private def differentLossAtSameDay := personalFrom { second.incident with damage := { loss with key := { loss.key with id := "Schaden S3" } } } .responsible
private def joint : JointClaim := ⟨.personal first, .personal second, .yes⟩
private def jointForeign : JointClaim := { joint with second := .personal differentLossAtSameDay }
private def jointOpen : JointClaim := { joint with concurrenceForSameLoss := .unknown }
private def appointedAssociation : AssociationClaim :=
  let i := incident "Betreuungsverein V" "Ellis"
  ⟨i, ⟨i.key, .yes, .yes⟩, ⟨i.key, i.holder, "Ellis", .association i.holder, .employee, .yes, .yes⟩⟩
private def personallyAppointed : AssociationClaim := {
  appointedAssociation with attribution := { appointedAssociation.attribution with appointmentKind := .personal "Ellis" } }
private def foreignWorker : AssociationClaim := {
  appointedAssociation with attribution := { appointedAssociation.attribution with employeeOrMember := "Fremde Person" } }
private def openAttribution : AssociationClaim := {
  appointedAssociation with attribution := { appointedAssociation.attribution with functionsAttributedAsConstitutionalRepresentative := .unknown } }
private def no (g : Guard) : Prop := g.established false = true
private def yes (g : Guard) : Prop := g.established = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem damage_liability_uses_office_at_breach_and_bound_causation :
  yes first.liable ∧ openBy noHistory.liable ∧ no noCause.liable ∧
  no (personalFrom { first.incident with damage := { loss with occurred := Event.known 38 } } .responsible).liable ∧
  openBy ({ first with causation := differentLossAtSameDay.causation } : PersonalClaim).liable := by decide

theorem absence_of_defense_evidence_differs_from_completed_exoneration_review :
  yes exonerated.exempt ∧ no exonerated.liable ∧ yes second.liable ∧
  openBy noDefense.liable ∧ openBy noDefense.exempt ∧
  openBy ({ first with defense := some ⟨first.incident.key, 86, .exonerated⟩ } : PersonalClaim).liable := by decide

theorem joint_liability_requires_the_same_loss_for_distinct_liable_caretakers :
  yes joint.jointAndSeveral ∧ no jointForeign.jointAndSeveral ∧ openBy jointOpen.jointAndSeveral ∧
  no ({ joint with second := .personal first } : JointClaim).jointAndSeveral ∧
  no ({ joint with second := .personal exonerated } : JointClaim).jointAndSeveral := by decide

theorem attribution_requires_the_actual_association_appointment_and_the_same_worker :
  yes appointedAssociation.liable ∧ no personallyAppointed.liable ∧ no foreignWorker.liable ∧ openBy openAttribution.liable ∧
  yes ({ appointedAssociation with attribution := { appointedAssociation.attribution with roleAtConduct := .member } } : AssociationClaim).liable ∧
  no ({ appointedAssociation with attribution := { appointedAssociation.attribution with personalFault := .no } } : AssociationClaim).liable := by decide

private def caseRow (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"BETREUERHAFTUNG-" ++ id, description, findings, some loss.asOf, [], []⟩

def cases : List PackageCase := [
  caseRow "PAST-BREACH" "Amt bei dem rechtlich bestimmten Unterlassen t45 und späterer Schaden t62 sind belegt. Bei der Haftungsprüfung t120 ist das Amt bereits beendet."
    first.findings,
  caseRow "PAST-OFFICE-OPEN" "Das Unterlassen ist rechtlich eingeordnet. Ein zu t45 gehörender Amtsbeleg fehlt."
    noHistory.findings,
  caseRow "CAUSATION-REFUTED" "Die Pflichtverletzung ist belegt. Der geltend gemachte Schaden stammt nach Feststellung aus einem anderen Ereignis."
    noCause.findings,
  caseRow "EXONERATED" "Für genau dieses Unterlassen ist Nichtvertretenmüssen im aktuellen Prüfstand festgestellt."
    exonerated.findings,
  caseRow "EXONERATION-REVIEW-OPEN" "Die Pflichtverletzung und der verursachte Schaden sind belegt. Die Entlastungsfrage ist offen."
    noDefense.findings,
  caseRow "EXONERATION-FAILED-AFTER-REVIEW" "Die Entlastung blieb nach abgeschlossener rechtlicher Prüfung ohne Erfolg."
    second.findings,
  caseRow "CONCURRENT-LIABILITY" "Zwei verschiedene Betreuer sind für denselben Schaden nebeneinander verantwortlich."
    joint.findings,
  caseRow "DIFFERENT-LOSSES" "Beide Pflichtverletzungen sind belegt. Sie betreffen zwei verschiedene Schäden am selben Tag."
    jointForeign.findings,
  caseRow "CONCURRENCE-OPEN" "Für die benannten Personen bestehen Haftungsbefunde. Ihr Verhältnis in derselben Schadensposition ist offen."
    jointOpen.findings,
  caseRow "ASSOCIATION-APPOINTED" "Der Verein war selbst als Betreuer im Amt. Die schuldhafte Pflichtverletzung seines Mitarbeiters ist ihm rechtlich zugeordnet."
    appointedAssociation.findings,
  caseRow "PERSONAL-APPOINTMENT" "Ein persönlich bestellter Vereinsmitarbeiter ist vom selbst bestellten Verein zu unterscheiden."
    personallyAppointed.findings,
  caseRow "UNRELATED-WORKER" "Der Zurechnungsbefund bezeichnet eine andere Person als den Handelnden."
    foreignWorker.findings,
  caseRow "ASSOCIATION-ATTRIBUTION-OPEN" "Die Vereinsbestellung und Mitgliedschaft oder Beschäftigung sind belegt. Der funktionale Zurechnungsbezug ist offen."
    openAttribution.findings]

end Examples

def package : Package := ⟨"adult-care-liability", "Haftung von Betreuern und Betreuungsvereinen nach § 1826 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareLiability
