import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CommercialRemuneration

open BGB.AvoidanceGrounds (Moment Observation)
open CommercialTransaction (Party)

abbrev commissionSource := "hgb.354.1.1.usual-commission"
abbrev storageSource := "hgb.354.1.1.usual-storage-amount"
abbrev performanceSource := "hgb.354.2.1.interest-from-performance"

inductive AdvanceKind where
  | loan | advance | expenditure | otherOutlay | unrelated | unresolved
  deriving Repr

structure Review where
  assess : CompanyRegister.Assessment
  merchant : Party
  recipient : String
  service : Observation
  businessServiceForRecipient : Evidence
  storage : Evidence
  remunerationOtherwiseAgreed : Evidence
  place : String
  usualCommissionMinor : Option Nat
  usualStorageMinor : Option Nat
  outlay : Observation
  advanceKind : AdvanceKind
  outlayForRecipientInBusiness : Evidence
  interestOtherwiseAgreed : Evidence
  deriving Repr

private def Review.merchantPerformance (r : Review) (event : Observation) (source : String) : Guard :=
  .all [
    r.assess.scope source,
    .check "Die Leistung gilt einem anderen Empfänger"
      (!r.recipient.isEmpty && r.recipient != r.merchant.id),
    event.seen r.assess.asOf "Leistung" [source],
    match event.when? with
    | some time => r.merchant.merchantAt time source
    | none => .fact "Kaufmannseigenschaft im Leistungszeitpunkt" .unknown [source]]

def Review.commission (r : Review) : Guard := .all [
  r.merchantPerformance r.service commissionSource,
  .fact "Betriebliche Geschäftsbesorgung oder Dienstleistung auf tragfähiger Grundlage für den Empfänger"
    r.businessServiceForRecipient [commissionSource],
  .deny (.fact "Eine wirksame abweichende Vergütungsabrede greift"
    r.remunerationOtherwiseAgreed [commissionSource])]

def Review.storageFee (r : Review) : Guard := .all [
  r.commission,
  .fact "Bei der Leistung handelt es sich um Aufbewahrung" r.storage [storageSource]]

private def Review.localAmount (r : Review) (guard : Guard) (amount : Option Nat) : Option Nat :=
  if guard.established && !r.place.isEmpty then amount else none

def Review.commissionMinor (r : Review) : Option Nat :=
  r.localAmount r.commission r.usualCommissionMinor

def Review.storageMinor (r : Review) : Option Nat :=
  r.localAmount r.storageFee r.usualStorageMinor

def Review.interestFromPerformance (r : Review) : Guard := .all [
  r.merchantPerformance r.outlay performanceSource,
  .fact "Die vermögenswerte Leistung erfolgte betrieblich für den Empfänger"
    r.outlayForRecipientInBusiness [performanceSource],
  match r.advanceKind with
  | .loan | .advance | .expenditure | .otherOutlay => .top
  | .unrelated => .bottom
  | .unresolved => .fact "Die Art der Leistung ist ungeklärt" .unknown [performanceSource],
  .deny (.fact "Eine wirksame abweichende Zinsabrede greift" r.interestOtherwiseAgreed [performanceSource])]

def Review.accrualStart (r : Review) : Option Moment :=
  if r.interestFromPerformance.established then
    r.outlay.when?.map fun time => ⟨time.day, 0⟩
  else none

end GermanLegalLean.HGB.CommercialRemuneration
