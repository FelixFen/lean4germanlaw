import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CurrentAccount

open BGB.AvoidanceGrounds (Moment Observation)
open CommercialTransaction (Party)

abbrev definitionSource := "hgb.355.1.1.current-account"
abbrev interestSource := "hgb.355.1.1.surplus-interest-including-interest"
abbrev periodSource := "hgb.355.2.1.default-annual-closing"
abbrev terminationSource := "hgb.355.3.1.ordinary-termination"
abbrev paymentSource := "hgb.355.3.1.payment-after-termination"

structure Relation where
  id : String
  assess : CompanyRegister.Assessment
  merchant : Party
  counterparty : String
  establishedOn : Observation
  mutualBusiness : Evidence
  includesClaimsPerformancesAndInterest : Evidence
  regularNettingAndBalance : Evidence
  deriving Repr

def Relation.hasParticipant (r : Relation) (person : String) : Bool :=
  !person.isEmpty && (person == r.merchant.id || person == r.counterparty)

def Relation.isCurrentAccount (r : Relation) : Guard := .all [
  r.assess.scope definitionSource,
  .check "Kontokorrent und voneinander verschiedene Beteiligte sind bezeichnet"
    (!r.id.isEmpty && !r.counterparty.isEmpty && r.counterparty != r.merchant.id),
  r.establishedOn.seen r.assess.asOf "Begründung der laufenden Rechnung" [definitionSource],
  match r.establishedOn.when? with
  | some time => r.merchant.merchantAt time definitionSource
  | none => .fact "Kaufmannseigenschaft bei Begründung" .unknown [definitionSource],
  .fact "Eine Geschäftsverbindung mit beiderseitigen Ansprüchen und Leistungen liegt vor"
    r.mutualBusiness [definitionSource],
  .fact "Die Verrechnung erfasst Ansprüche und Leistungen nebst Zinsen"
    r.includesClaimsPerformancesAndInterest [definitionSource],
  .fact "Die Parteien rechnen regelmäßig ab und stellen den Überschuss fest"
    r.regularNettingAndBalance [definitionSource]]

def Relation.eventInAccount (r : Relation) (event : Observation) (description source : String) : Guard :=
  .all [r.isCurrentAccount, event.seen r.assess.asOf description [source],
    match r.establishedOn.when?, event.when? with
    | some start, some time =>
      .check "Das Ereignis fällt in den Zeitraum seit Beginn der laufenden Rechnung" (start.noLaterThan time)
    | _, _ => .top]

structure Balance where
  claimant : String
  surplusMinor : Option Nat
  deriving Repr

def Balance.positiveSurplus (b : Balance) (r : Relation) (source : String) : Guard := .all [
  .check "Der bezeichnete Gläubiger ist an der laufenden Rechnung beteiligt" (r.hasParticipant b.claimant),
  match b.surplusMinor with
  | some amount => .check "Der bezeichnete Beteiligte hat einen Überschuss" (amount > 0)
  | none => .fact "Ob ein Überschuss besteht, ist offen" .unknown [source]]

structure Closing where
  account : Relation
  closed : Observation
  rendered : Evidence
  balance : Balance
  deriving Repr

def Closing.establishedClosing (c : Closing) : Guard := .all [
  c.account.eventInAccount c.closed "Rechnungsabschluss" interestSource,
  .fact "Der Vorgang ist ein tatsächlicher Rechnungsabschluss" c.rendered [interestSource]]

def Closing.surplusInterest (c : Closing) : Guard := .all [
  c.establishedClosing, c.balance.positiveSurplus c.account interestSource]

def Closing.interestBaseMinor (c : Closing) : Option Nat :=
  if c.surplusInterest.established then c.balance.surplusMinor else none

def Closing.accrualStart (c : Closing) : Option Moment :=
  if c.surplusInterest.established then
    c.closed.when?.map fun time => ⟨time.day, 0⟩
  else none

def Relation.annualClosing (r : Relation) (alternativeSchedule : Evidence) : Guard := .all [
  r.isCurrentAccount,
  .deny (.fact "Ein anderer Abschlusszeitraum ist bestimmt" alternativeSchedule [periodSource])]

structure Termination where
  account : Relation
  declared : Observation
  otherwiseEffective : Evidence
  defaultRightModified : Evidence
  deriving Repr

def Termination.ordinaryTermination (t : Termination) : Guard := .all [
  t.account.eventInAccount t.declared "Kündigung der laufenden Rechnung" terminationSource,
  .fact "Die Kündigung erfüllt die weiteren Wirksamkeitsvoraussetzungen"
    t.otherwiseEffective [terminationSource],
  .deny (.fact "Eine bindende abweichende Kündigungsregel greift"
    t.defaultRightModified [terminationSource])]

def Termination.paymentAfterTermination (t : Termination) (balance : Balance)
    (resultingBalance : Evidence) : Guard := .all [
  t.ordinaryTermination,
  .fact "Der Überschuss ergibt sich aus der Abrechnung nach dieser Kündigung" resultingBalance [paymentSource],
  balance.positiveSurplus t.account paymentSource]

end GermanLegalLean.HGB.CurrentAccount
