import GermanLegalLean.Statutes.HGB.LegalEntityRegistration
import GermanLegalLean.Statutes.HGB.InsolvencyRegister

namespace GermanLegalLean.HGB.LegalEntityRegisterChanges

open BGB.AvoidanceGrounds (Moment Observation)
open LegalEntityRegistration (Entity RegisterEntry directorsMatch)

abbrev factsSource := "hgb.34.1.1.report-changed-registered-facts-or-charter"
abbrev dissolutionSource := "hgb.34.1.1.report-non-insolvency-dissolution"
abbrev liquidatorsSource := "hgb.34.1.1.report-liquidators-their-authority-and-changes"
abbrev referenceSource := "hgb.34.2.1.reference-documents-for-other-charter-amendments"
abbrev actorsSource := "hgb.34.3.1.board-or-liquidators-file"
abbrev courtsSource := "hgb.34.4.1.court-appointed-members-entered-ex-officio"
abbrev insolvencySource := "hgb.34.5.1.apply-insolvency-register-rules"

def RegisterEntry.particularsChanged (old new : RegisterEntry) : Bool :=
  old.firm != new.firm || old.seat != new.seat || old.purpose != new.purpose ||
  old.duration != new.duration || !directorsMatch new.directors old.directors

inductive LiquidatorFact where
  | persons | authority | changedPersons | changedAuthority
  deriving Repr

inductive AppointedRole where
  | board | liquidator | other
  deriving BEq, Repr

inductive Event where
  | registeredFacts (before after : RegisterEntry)
  | charter (amendmentId : String) (affectsRecordedParticulars : Evidence)
  | dissolution (resultOfOpening : Evidence)
  | liquidators (fact : LiquidatorFact)
  | judicialAppointment (role : AppointedRole) (person : String)
  | insolvency (proceeding : String) (decision : InsolvencyRegister.Decision)
  | other | unresolved
  deriving Repr

structure Review where
  entity : Entity
  event : Event
  effective : Observation
  legallyEffective : Evidence
  deriving Repr

def Review.validEvent (r : Review) (source : String) : Guard := .all [
  r.entity.scope source,
  r.effective.seen r.entity.assessment.asOf "Die konkrete Änderung oder Entscheidung ist wirksam geworden" [source],
  .fact "Das Ereignis ist rechtswirksam und betrifft diese juristische Person" r.legallyEffective [source]]

def Review.requiresFactsFiling (r : Review) : Guard := .all [
  r.validEvent factsSource,
  match r.event with
  | .registeredFacts before after =>
    .check "Es ändert sich mindestens eine Registerangabe nach § 33 Abs. 2 Satz 2 oder 3"
      (before.entityId == r.entity.id && after.entityId == r.entity.id && RegisterEntry.particularsChanged before after)
  | .charter amendment _ => .check "Die wirksame Satzungsänderung ist bezeichnet" (!amendment.isEmpty)
  | .unresolved => .fact "Eine Änderung der eingetragenen Tatsachen oder Satzung liegt vor" .unknown [factsSource]
  | _ => .bottom]

def Review.requiresDissolutionFiling (r : Review) : Guard := .all [
  r.validEvent dissolutionSource,
  match r.event with
  | .dissolution fromOpening =>
    .deny (.fact "Die Auflösung beruht auf der Eröffnung des Insolvenzverfahrens" fromOpening [dissolutionSource])
  | _ => .bottom]

def Review.requiresLiquidatorFiling (r : Review) : Guard := .all [
  r.validEvent liquidatorsSource,
  match r.event with
  | .liquidators _ => .top
  | _ => .bottom]

def Review.ordinaryFiling (r : Review) : Guard :=
  .any [r.requiresFactsFiling,r.requiresDissolutionFiling,r.requiresLiquidatorFiling]

structure DocumentReference where
  amendmentId : String
  entityId : String
  court : String
  filed : Observation
  appliesToAmendment : Evidence
  deriving Repr

def DocumentReference.suffices (ref : DocumentReference) (r : Review) : Guard := .all [
  r.requiresFactsFiling,
  match r.event with
  | .charter amendment affects => .all [
    .check "Die Bezugnahme bezeichnet die bei diesem Gericht eingereichte konkrete Änderungsurkunde"
      (ref.amendmentId == amendment && ref.entityId == r.entity.id && ref.court == r.entity.court),
    ref.filed.seen r.entity.assessment.asOf "Die Urkunde wurde beim Registergericht eingereicht" [referenceSource],
    .fact "Die Urkunde belegt dieselbe Satzungsänderung" ref.appliesToAmendment [referenceSource],
    .deny (.fact "Die Satzungsänderung betrifft anzumeldende Registerangaben nach § 33 Abs. 2 Satz 2 oder 3"
      affects [referenceSource])]
  | _ => .bottom]

structure UpdateApplication where
  entityId : String
  filer : AppointedRole
  firstLiquidatorsApplied : Observation
  proposedEntry : Moment
  receiver : CommercialRegisterFiling.RegisterApplication
  authorised : Evidence
  deriving Repr

def UpdateApplication.correctOrgan (a : UpdateApplication) (r : Review) : Guard := .all [
  r.ordinaryFiling,
  .check "Die Anmeldung und der beabsichtigte Eintrag betreffen diese juristische Person"
    (a.entityId == r.entity.id && a.proposedEntry.noLaterThan r.entity.assessment.asOf),
  (match a.firstLiquidatorsApplied with
   | .absent => .check "Vor Anmeldung der ersten Liquidatoren meldet der Vorstand an" (a.filer == .board)
   | .occurred filed =>
     .check "Die Anmeldung stammt vom für die Eintragung zuständigen Organ"
       (a.filer == (if !a.proposedEntry.noLaterThan filed then .liquidator else .board))
   | .unknown => .fact "Ob die ersten Liquidatoren vor dem Eintrag angemeldet sind, ist offen" .unknown [actorsSource]
   | .disputed => .fact "Die Anmeldung der ersten Liquidatoren vor dem Eintrag ist streitig" .disputed [actorsSource]),
  .fact "Die Anmeldung geht auf die zur Vertretung berechtigten Personen des Organs zurück" a.authorised [actorsSource],
  a.receiver.authenticatedReceiptAt r.entity.assessment r.entity.court]

def Review.judicialAppointmentEntry (r : Review) : Guard := .all [
  r.validEvent courtsSource,
  match r.event with
  | .judicialAppointment role person => .check "Das Gericht bestellt ein bezeichnetes Vorstandsmitglied oder einen Liquidator"
    (role != .other && !person.isEmpty)
  | _ => .bottom]

def Review.insolvencyCase (r : Review) : Guard :=
  match r.event with
  | .insolvency proceeding decision => .all [
    r.entity.scope insolvencySource,
    .check "Die Insolvenzentscheidung betrifft das bezeichnete Verfahren und diese juristische Person"
      (!proceeding.isEmpty && decision.proceeding == proceeding && decision.debtor == r.entity.id),
    .check "Die aktuelle Registerregel nach dem DiRUG gilt"
      (CommercialRegisterPublication.dirugStart.noLaterThan r.entity.assessment.asOf),
    decision.event.covered]
  | _ => .bottom

def Review.insolvencyEntry (r : Review) : Guard := .all [
  r.insolvencyCase,
  match r.event with
  | .insolvency _ decision =>
    decision.recordableAt r.entity.assessment.asOf
  | _ => .bottom]

end GermanLegalLean.HGB.LegalEntityRegisterChanges
