import GermanLegalLean.Statutes.BGB.HolidayWithdrawalAndPayments
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.HolidayWithdrawalConsequences

open HolidayRightsContracts (Accommodation)
open HolidayWithdrawalAndPayments (ContractRef WithdrawalClock WithdrawalAct)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev costsSource := "bgb.357c.1.1.consumer-bears-no-withdrawal-costs"
abbrev refundSource := "bgb.357c.1.2.refund-established-contract-performance-and-unwinding-costs"
abbrev remunerationSource := "bgb.357c.1.3.no-remuneration-for-services-or-provided-accommodation"
abbrev lossSource := "bgb.357c.2.compensate-attributed-value-loss-only-for-improper-use"

private def premise (source label : String) (e : Evidence) : Guard := .fact label e [source]

private def observed (e : Occurrence) (s : HolidayWithdrawalAndPayments.Subject) (source label : String) : Guard :=
  .all [.check "Der konkrete Vorgang ist bezeichnet" !e.name.isEmpty,e.observed s.asOf label [source]]

structure BoundExercise where
  contract : ContractRef
  declaration : String
  effectiveEvent : Occurrence
  byThisConsumerAndLegallyEffective : Evidence := .unknown
  deriving Repr

inductive ExerciseProof where
  | reviewed (clock : WithdrawalClock) (declaration : WithdrawalAct)
  | bound (exercise : BoundExercise)
  | unknown | disputed
  deriving Repr

structure Review where
  subject : HolidayWithdrawalAndPayments.Subject
  exercise : ExerciseProof
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard :=
  let s := r.subject
  .all [s.scope, match r.exercise with
    | .reviewed clock declaration => .all [clock.main.subject.ref.scope s,
        .check "Vertragsart, Abschlusszeit und Bewertungszeit der Widerrufsakte stimmen mit diesem Geschäft überein"
          (clock.main.subject.family == s.family && clock.main.subject.asOf == s.asOf &&
            clock.main.subject.classification.context.contract.atTime == s.classification.context.contract.atTime),
        declaration.effective clock]
    | .bound external => .all [external.contract.scope s,
        .check "Die wirksam gewordene Widerrufserklärung ist konkret bezeichnet" !external.declaration.isEmpty,
        observed external.effectiveEvent s source "Wirksamwerden der konkret zugeordneten Widerrufserklärung",
        premise source "Der Verbraucher hat das gesetzliche Widerrufsrecht zu diesem Vertrag wirksam ausgeübt"
          external.byThisConsumerAndLegallyEffective]
    | .unknown => premise source "Wirksamer Widerruf dieses Geschäfts ist zu beurteilen" .unknown
    | .disputed => premise source "Wirksamer Widerruf des konkreten Geschäfts ist streitig" .disputed]

private def Review.separateOccurrence (r : Review) (e : Occurrence) (source label : String) : Guard :=
  let withdrawal : List Occurrence := match r.exercise with
    | .reviewed clock act =>
      let passage : List Occurrence := if (act.receiptGuard clock).established then
        (act.receipt.selected.map fun delivery => delivery.received.occurrence).toList else []
      act.dispatched.occurrence :: passage
    | .bound exercise => [exercise.effectiveEvent]
    | _ => []
  .all [observed e r.subject source label,
    if withdrawal.any (fun x => x.established == .yes && e.established == .yes &&
          x.name == e.name && x.atTime != e.atTime) then
      premise source "Zwei positiv belegte Vorgänge teilen trotz verschiedener Zeitpunkte dieselbe Ereigniskennung" .disputed
    else .top]

inductive ExpenseBasis where
  | conclusion | performance | unwinding | independent | unknown | disputed
  deriving Repr

def ExpenseBasis.covered (basis : ExpenseBasis) (source : String) : Guard :=
  match basis with
  | .conclusion => .check "Ausgabe betrifft den Vertragsschluss" true
  | .performance => .check "Ausgabe betrifft die Vertragsdurchführung" true
  | .unwinding => .check "Ausgabe betrifft die Rückabwicklung dieses Vertrags" true
  | .independent => .check "Ausgabe ist auf ein unabhängiges Geschäft zurückzuführen" false
  | .unknown => premise source "Ausgabe gehört zu Vertrag, Durchführung oder Rückabwicklung" .unknown
  | .disputed => premise source "Rechtliche Zuordnung der Ausgabe ist streitig" .disputed

structure Expense where
  contract : ContractRef
  id : String
  incurred : Occurrence
  basis : ExpenseBasis
  legallyAttributedToThisAgreement : Evidence := .unknown
  paidByThisConsumer : Evidence := .unknown
  paidCents : Datum Nat := .unknown
  deriving Repr

def Expense.checked (x : Expense) (r : Review) (source : String) : Guard := .all [
  r.scope source,x.contract.scope r.subject,
  .check "Beurteilte Ausgabenposition ist genau bezeichnet" !x.id.isEmpty,
  r.separateOccurrence x.incurred source "Entstehung der Ausgabenposition",
  x.basis.covered source,
  premise source "Die konkret bezeichnete Ausgabe fällt diesem Geschäft und diesem Verbraucher zu" x.legallyAttributedToThisAgreement]

def Expense.consumerExempt (x : Expense) (r : Review) : Guard := x.checked r costsSource

def Expense.refundable (x : Expense) (r : Review) : Guard := .all [x.checked r refundSource,
  premise refundSource "Der Verbraucher hat diese Ausgabe tatsächlich getragen" x.paidByThisConsumer]

def Expense.refundAmount (x : Expense) (r : Review) : Guard × Option Nat :=
  let checked := Guard.all [x.refundable r,
    x.paidCents.checked "Tatsächlich getragener Centbetrag der Ausgabe" [refundSource] (fun cents =>
      .check "Der geltend gemachte Zahlbetrag ist positiv" (0 < cents))]
  (checked,if checked.established then x.paidCents.value? else none)

inductive RemunerationKind where
  | service | lodging | outside | unknown | disputed
  deriving Repr

structure Remuneration where
  contract : ContractRef
  id : String
  kind : RemunerationKind
  provision : Occurrence
  connectedWithThisPart : Evidence := .unknown
  deriving Repr

def Remuneration.excluded (p : Remuneration) (r : Review) : Guard := .all [
  r.scope remunerationSource,p.contract.scope r.subject,
  .check "Vergütungsposition ist als dieselbe Dienstleistung oder Gebrauchsüberlassung bezeichnet" !p.id.isEmpty,
  r.separateOccurrence p.provision remunerationSource "Dem Verbraucher erbrachte Leistung oder Gebrauchsüberlassung",
  premise remunerationSource "Die erbrachte Leistung ist genau der Vergütungsposition des widerrufenen Vertrags zugeordnet"
    p.connectedWithThisPart,
  match p.kind with
  | .service => .check "Geltend gemacht ist Vergütung für geleistete Dienste" true
  | .lodging => .check "Geltend gemacht ist Vergütung für die Überlassung der Unterkunft zur Nutzung" true
  | .outside => .check "Vergütungsposition betrifft eine andere Rechtsbeziehung oder Anspruchsgrundlage" false
  | .unknown => premise remunerationSource "Entgelt betrifft Dienste oder die Überlassung der Unterkunft" .unknown
  | .disputed => premise remunerationSource "Gegenstand der Vergütungsposition ist streitig" .disputed]

private structure AccommodationIdentity where
  id : String
  movable : Bool
  whole : Option String
  deriving BEq

private def accommodationIdentity : Accommodation → Option AccommodationIdentity
  | .building id _ => some ⟨id,false,none⟩
  | .partOfBuilding building id _ => some ⟨id,false,some building⟩
  | .movable id _ => some ⟨id,true,none⟩
  | .partOfMovable dwelling id _ => some ⟨id,true,some dwelling⟩
  | _ => none

private def sameAccommodation (a expected : Accommodation) : Guard :=
  match accommodationIdentity a,accommodationIdentity expected with
  | some actual,some listed =>
    if actual.id == listed.id && actual != listed then
      premise lossSource "Akte und Nutzungsbeleg stimmen zur Art der Unterkunft mit derselben Kennung nicht überein" .disputed
    else .check "Wertverlust betrifft genau die in der Vertragsakte bestimmte Unterkunft" (actual == listed)
  | _,_ => premise lossSource "Art und Identität der konkret benutzten Unterkunft" .unknown

private def assignedInPool (a : Accommodation) (pool : HolidayRightsContracts.HousingPool)
    (s : HolidayWithdrawalAndPayments.Subject) : Guard :=
  let entries := pool.accommodationOptions.filter fun entry =>
    match accommodationIdentity entry,accommodationIdentity a with
    | some listed,some actual => listed.id == actual.id
    | _,_ => false
  let assessments := entries.map (sameAccommodation a)
  if assessments.any (fun judgment => judgment.gaps.any (fun item => item.evidence == .disputed)) then
    premise lossSource "Für dieselbe Unterkunft nennt der zugeordnete Bestand widersprüchliche Gebäudedaten"
      .disputed
  else .all [pool.qualifies s.classification.context,.any assessments]

private def assignedAccommodation (a : Accommodation) (s : HolidayWithdrawalAndPayments.Subject) : Guard :=
  match s.classification.terms with
  | .timeshare terms => match terms.dwelling with
    | .direct dwelling => .all [dwelling.qualifies,sameAccommodation a dwelling]
    | .choice pool => assignedInPool a pool s
    | .unknown => premise lossSource "Unterkunft gehört zum bestimmten Wohnrecht" .unknown
    | .disputed => premise lossSource "Zuordnung zum Wohnrecht ist streitig" .disputed
  | _ => .top

structure LodgingLoss where
  contract : ContractRef
  accommodation : Accommodation
  useEvent : Occurrence
  underThisContract : Evidence := .unknown
  useAttributedToThisConsumer : Evidence := .unknown
  lossSeparatelyEstablished : Evidence := .unknown
  improperUse : Evidence := .unknown
  causalLinkForThisPart : Evidence := .unknown
  totalLossCents : Datum Nat := .unknown
  qualifyingPortionCents : Datum Nat := .unknown
  deriving Repr

def LodgingLoss.compensable (p : LodgingLoss) (r : Review) : Guard := .all [
  r.scope lossSource,p.contract.scope r.subject,p.accommodation.qualifies,assignedAccommodation p.accommodation r.subject,
  r.separateOccurrence p.useEvent lossSource "Konkret beurteilte Nutzung der Unterkunft",
  premise lossSource "Diese Unterkunft wurde im Rahmen des widerrufenen Geschäfts überlassen" p.underThisContract,
  premise lossSource "Die konkrete Nutzung ist dem Verbraucher des widerrufenen Vertrags rechtlich zuzurechnen"
    p.useAttributedToThisConsumer,
  premise lossSource "Ein konkret zugeordneter Wertverlust ist tatsächlich eingetreten" p.lossSeparatelyEstablished,
  premise lossSource "Die konkrete Nutzung der Unterkunft war nicht bestimmungsgemäß" p.improperUse,
  premise lossSource "Der geltend gemachte Anteil des Wertverlusts beruht gerade auf dieser Nutzung" p.causalLinkForThisPart]

def LodgingLoss.compensation (p : LodgingLoss) (r : Review) : Guard × Option Nat :=
  let checked := Guard.all [p.compensable r,
    p.qualifyingPortionCents.checked "Auf die nicht bestimmungsgemäße Nutzung entfallender Wertverlust in Cent" [lossSource] (fun part =>
      p.totalLossCents.checked "Gesamter Wertverlust derselben Unterkunft in Cent" [lossSource] (fun total =>
        .check "Der zugeordnete Teil ist positiv und überschreitet den Gesamtwertverlust nicht" (0 < part && part ≤ total)))]
  (checked,if checked.established then p.qualifyingPortionCents.value? else none)

end GermanLegalLean.BGB.HolidayWithdrawalConsequences
