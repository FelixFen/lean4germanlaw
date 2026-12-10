import GermanLegalLean.Statutes.BGB.SuretyScopeAndDefences
import GermanLegalLean.Statutes.BGB.JointDebtorContribution

namespace GermanLegalLean.BGB.SuretyRecourse

open SuretyAgreement
open SuretyScopeAndDefences (Review SharedLiability LiabilityLedger)
open JointDebtorContribution (TransferReview)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev transferSource := "bgb.774.1.1.claim-passes-to-surety-to-extent-of-actual-satisfaction"
abbrev prioritySource := "bgb.774.1.2.acquired-claim-not-enforced-to-the-creditors-prejudice"
abbrev independentDefenceSource := "bgb.774.1.3.principal-debtors-defences-from-surety-relationship-remain"
abbrev cosuretySource := "bgb.774.2.1.contribution-between-co-sureties-only-under-section-426"

structure PaymentTransition where
  consideration : CurePayment
  coverageAtPayment : LiabilityLedger
  outstandingImmediatelyBefore : Datum Nat := .unknown
  valueAtPaymentIsCompleteForThisDebt : Evidence := .unknown
  actuallyPaidUnderThisGuaranteeCents : Datum Nat := .unknown
  paymentPortionLegallyAllocatedToThisSuretyship : Evidence := .unknown
  deriving Repr

def PaymentTransition.transfers (p : PaymentTransition) (r : Review) (asOf : Tick) : Guard × Option Nat :=
  let pay := p.consideration
  let key := r.key
  let (effective,coverage) :=
    if (r.active pay.payment.atTime).established then p.coverageAtPayment.amount r pay.payment.atTime
    else
      let asSurety := {pay with principalDischargedCents := p.actuallyPaidUnderThisGuaranteeCents}
      let (healed,portion) := asSurety.extent r.undertaking r.declaration r.commercial pay.payment.atTime
      match portion with
      | some portion =>
        let (withinLimits,extent) := p.coverageAtPayment.limits.apply portion
        (.all [healed,withinLimits],extent)
      | none => (healed,none)
  let checked := Guard.all [
    effective,
    .check "Die eigene Erfüllungsleistung des Bürgen und die gesicherte Schuld sind zugeordnet"
      (pay.key == key && pay.paidBy == key.surety && !pay.receivedBy.isEmpty &&
        p.coverageAtPayment.key == key && p.coverageAtPayment.assessedAt == pay.payment.atTime),
    (if pay.receivedBy == key.forDebt.creditor then .top
     else fact transferSource "Die befriedigende Leistung ging an einen empfangsberechtigten Dritten"
       pay.authorizedToReceiveForCreditor),
    pay.payment.observed asOf "Der Bürge hat tatsächlich geleistet" [transferSource],
    followedBy r.undertaking.accepted pay.payment pay.paidAfterUndertakingAtSameTime transferSource,
    fact transferSource "Die Leistung befriedigt den Gläubiger im Umfang genau dieser Forderung"
      pay.fulfillsExactlyThisPrincipalObligation,
    fact transferSource "Der rechtlich abgegrenzte Zahlungsanteil wurde gerade als Bürge aufgrund dieser Bürgschaft erbracht"
      p.paymentPortionLegallyAllocatedToThisSuretyship,
    fact transferSource "Zugrunde liegende offene Schuld ist unmittelbar vor diesem Erfüllungsereignis festgestellt"
      p.valueAtPaymentIsCompleteForThisDebt,
    p.outstandingImmediatelyBefore.checked "Offener Hauptforderungsbetrag unmittelbar vor der Leistung" [transferSource] (fun original =>
      pay.principalDischargedCents.checked "Durch Leistung des Bürgen befriedigter Betrag" [transferSource] (fun amount =>
        if original < amount then
          fact transferSource "Der angegebene Befriedigungsbetrag überschreitet widersprüchlich die festgestellte Hauptschuld" .disputed
        else p.actuallyPaidUnderThisGuaranteeCents.checked "Ausgewiesener als Bürge erfüllter Zahlungsanteil" [transferSource] (fun allocated =>
          match coverage with
          | some ceiling =>
            if allocated > amount || allocated > ceiling then
              fact transferSource "Zahlungszuordnung, Befriedigung und rechtlicher Bürgschaftsumfang widersprechen sich" .disputed
            else .check "Ein positiver Anteil ist im konkret aufgeteilten Bürgschaftsumfang geleistet" (0 < allocated)
          | none => gap transferSource "Der bei der Erfüllung tatsächlich abgedeckte Haftungsumfang")))]
  (checked,if checked.established then p.actuallyPaidUnderThisGuaranteeCents.value? else none)

structure AssertionOfAssignedClaim where
  key : SuretyKey
  underlyingPayment : String
  claimant : String
  assertion : Occurrence
  askedCents : Datum Nat := .unknown
  enforcementWouldPrejudiceOriginalCreditor : Evidence := .unknown
  assertionAfterPaymentIfSameTime : Evidence := .unknown
  deriving Repr

def AssertionOfAssignedClaim.allowedWithoutPrejudice (a : AssertionOfAssignedClaim) (p : PaymentTransition)
    (r : Review) (asOf : Tick) : Guard :=
  let (validated,transferred) := p.transfers r asOf
  .all [validated,
    .check "Geltendmachung durch den Bürgen gehört zur konkret bezeichneten Erfüllung und Forderung"
      (a.key == r.key && a.underlyingPayment == p.consideration.payment.name && a.claimant == r.key.surety),
    a.assertion.observed asOf "Geltendmachung des übergegangenen Teils" [prioritySource],
    followedBy p.consideration.payment a.assertion a.assertionAfterPaymentIfSameTime prioritySource,
    .deny (fact prioritySource "Die konkret begehrte Durchsetzung geht zulasten des ursprünglich gesicherten Gläubigers"
      a.enforcementWouldPrejudiceOriginalCreditor),
    a.askedCents.checked "Geltend gemachter Teilbetrag in Cent" [prioritySource] (fun asked =>
      match transferred with
      | some limit => .check "Durchgesetzter Teil überschreitet den erworbenen Betrag nicht" (0 < asked && asked ≤ limit)
      | none => gap prioritySource "Umfang des bereits gesetzlich übergegangenen Teils")]

structure PrincipalDefenceAfterTransfer where
  key : SuretyKey
  assessedAt : Tick
  debtor : String
  surety : String
  relationship : String
  legallyRelevantDefenceFromThisRelationship : Evidence := .unknown
  deriving Repr

def PrincipalDefenceAfterTransfer.retained (d : PrincipalDefenceAfterTransfer) (p : PaymentTransition)
    (r : Review) (asOf : Tick) : Guard := .all [
  (p.transfers r asOf).1,
  .check "Einwendung stammt aus dem konkreten Verhältnis zwischen Hauptschuldner und Bürge"
    (d.key == r.key && d.assessedAt == asOf && d.debtor == r.key.forDebt.debtor &&
      d.surety == r.key.surety && !d.relationship.isEmpty),
  fact independentDefenceSource "Der Hauptschuldner hat im bezeichneten Innenverhältnis gerade diese Einwendung"
    d.legallyRelevantDefenceFromThisRelationship]

structure CosuretyContribution where
  common : SharedLiability
  recourse : TransferReview
  paymentLinkedToSameCoveredPart : Evidence := .unknown
  deriving Repr

def CosuretyContribution.amount (c : CosuretyContribution) (payer other : Review) (asOf : Tick) : Guard × Option Nat :=
  let (shared,scopeAmount) := c.common.overlap payer other asOf
  let checked := Guard.all [shared,
    .check "§-426-Ausgleich gehört genau zu diesem Teil der gemeinsamen Bürgschaft und ihren beiden Bürgen"
      (c.recourse.debt.id == payer.key.forDebt.obligation &&
        c.recourse.debt.creditor == payer.key.forDebt.creditor &&
        c.recourse.debt.performance == c.common.part &&
        c.recourse.debt.asOf == asOf &&
        c.recourse.payment.payer == payer.key.surety &&
        c.recourse.recourse.againstDebtor == other.key.surety),
    fact cosuretySource "Die konkrete Zahlung und §-426-Ausgleichsakte betreffen den tatsächlich gemeinsam gedeckten Teil"
      c.paymentLinkedToSameCoveredPart,
    c.recourse.quantified,
    match c.recourse.numericCap with
    | some amounts => .check "Der berechnete Ausgleichsbetrag wird in Cent bestimmt" (amounts.unit == "Cent")
    | none => gap cosuretySource "Betragsmäßiger Innenausgleich nach § 426 BGB"]
  (checked,if checked.established then do
    let extent ← scopeAmount
    let value ← c.recourse.numericCap
    return min extent value.units
  else none)

end GermanLegalLean.BGB.SuretyRecourse
