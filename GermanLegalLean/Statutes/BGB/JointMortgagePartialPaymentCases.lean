import GermanLegalLean.Statutes.BGB.JointMortgagePartialPayment

namespace GermanLegalLean.BGB.JointMortgagePartialPaymentCases

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (MortgageRef ActiveSecurity Money)
open MortgageOnMultipleParcels (WholeMortgage ParcelSecurity)
open MortgageOwnerSatisfaction (OwnerCase OwnerSettlement PaymentBasis PartialDocumentation JointSettlementDocket)
open MortgageOwnerAndDebtorProtection (RegressOpponent)
open JointMortgageEffectsAndOwnerCharge (ParcelPosition)
open JointMortgagePartialPayment

set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

def cents (n : Nat) : Money := ⟨n,"Cent"⟩
def day (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2027 3 d,0⟩
def observed (d : Std.Time.Day.Ordinal) : Observation := .occurred (day d)

abbrev bank := "Bank am Markt"
abbrev borrower := "Tibors Betriebs GmbH"
abbrev payer := "Mina Werner"
abbrev bOwner := "Alicia Artur"
abbrev cOwner := "Clemens Noll"
abbrev claim := "Betriebsdarlehen BD 41"
abbrev group := "Gesamthypothek GH 08"
abbrev paid := "Zahlungsnachweis T 44"

def plotA : ParcelPosition := ⟨"Flurstück 172 (A)","Hypothek H-A"⟩
def plotB : ParcelPosition := ⟨"Flurstück 186 (B)","Hypothek H-B"⟩
def plotC : ParcelPosition := ⟨"Flurstück 201 (C)","Hypothek H-C"⟩

def mortgageAt (p : ParcelPosition) (owner : String) (time : Moment) : MortgageRef :=
  ⟨p.mortgage,⟨p.parcel,.land⟩,owner,bank,claim,.yes,time⟩
def row (p : ParcelPosition) (owner : String) (time : Moment := day 9) : ParcelSecurity :=
  ⟨⟨mortgageAt p owner time,observed 2,.yes,.yes⟩,group,.yes⟩
def portfolio : WholeMortgage :=
  ⟨group,bank,claim,day 9,cents 100000,.yes,[row plotA payer,row plotB bOwner,row plotC cOwner],.yes⟩
def ownerCase : OwnerCase := ⟨mortgageAt plotA payer (day 30),borrower,.ordinary,.yes⟩
def paymentBasis : PaymentBasis :=
  ⟨.dueTowardOwner (observed 5) .yes,⟨borrower,claim,.unknown,.unknown⟩⟩
def partialPayment : OwnerSettlement :=
  ⟨paid,plotA.mortgage,claim,plotA.parcel,payer,bank,observed 10,.yes,cents 40000,cents 100000,.yes,.performance .yes⟩
def review : Review := ⟨ownerCase,paymentBasis,partialPayment,portfolio,.yes,.yes,.yes⟩

def recourse (p : ParcelPosition) (result : RecourseAssessment) : ParcelRecourse :=
  ⟨group,p,claim,paid,observed 10,payer,bank,cents 40000,result⟩
def unpaidRecourse : List ParcelRecourse := [recourse plotB (.none .yes),recourse plotC (.none .yes)]
def limitedRecourse : List ParcelRecourse :=
  [recourse plotB (.claim "Ersatzvereinbarung B-22" (.owner bOwner) (cents 15000) .yes)]
def predecessorRecourse : List ParcelRecourse :=
  [recourse plotB (.claim "Ersatzvereinbarung B-07" (.predecessorOfOwner "Leona Frank" .yes) (cents 25000) .yes),
    recourse plotC (.none .yes)]
def allPaidRecourse : List ParcelRecourse :=
  [recourse plotB (.claim "Ersatzvertrag B-13" (.owner bOwner) (cents 40000) .yes)]

def letter : PartialDocumentation :=
  ⟨paid,plotA.mortgage,plotA.parcel,"Tatsächlicher gemeinsamer Hypothekenbrief HB 08",.yes,.principal,.yes,
    .partialCertificate "Zuständiges Notariat 22" .yes,.outcomeEventIsDecisive⟩

def ownerIsDebtor : Review := {review with owner.personalDebtor := payer}
def debtorUnknown : Review := {review with personalDebtorForThisClaimAtPayment := .unknown}
def merelyOffered : Review := {review with payment.method := .performance .no}
def unknownOwnership : Review := {review with payment.ownerAtEventEstablished := .unknown}
def strangerReceiver : Review := {review with payment.receiver := "Nicht der Gläubiger"}
def paidInFull : Review := {review with payment.amountSettled := cents 100000}
def wronglyTimedRecourse : List ParcelRecourse := limitedRecourse.map (fun x => {x with appliedAt := observed 12})
def wrongClaimRecourse : List ParcelRecourse := limitedRecourse.map (fun x => {x with claim := "Anderes Darlehen"})
def wrongOwnerRecourse : List ParcelRecourse :=
  [recourse plotB (.claim "Fremde Rechtsgrundlage" (.owner cOwner) (cents 15000) .yes)]
def excessiveRecourse : List ParcelRecourse :=
  [recourse plotB (.claim "Behaupteter Betrag" (.owner bOwner) (cents 45000) .yes)]
def duplicateRecourse : List ParcelRecourse := limitedRecourse ++ [recourse plotB (.none .yes)]
def sameOwnerOtherPlot : Review := {review with before.parcels := [row plotA payer,row plotB payer,row plotC cOwner]}
def newerPortfolio : Review := {review with before := {portfolio with
  asOf := day 12,parcels := [row plotA payer (day 12),row plotB bOwner (day 12),row plotC cOwner (day 12)]}}
def omittedPlot : ParcelPosition := ⟨"Flurstück ohne Akte", "Hypothek fehlt"⟩

private def sums (owner released retained : Nat) : Option ParcelAllocation :=
  some ⟨cents owner,cents released,cents retained⟩
private def byId (rules : List (Branch String)) (id : String) : Guard :=
  (rules.find? (·.id == id)).elim Guard.bottom (·.guard)
private def disputed (g : Guard) : Bool := !g.established && !g.established false && g.gaps.any (·.evidence == .disputed)
private def openOnly (g : Guard) : Bool := !g.established && !g.established false
private def atPayment := (day 10).tick?

theorem paid_part_moves_on_own_parcel_while_same_original_creditor_retains_a_remainder_on_every_parcel :
    review.claimPasses.established = true ∧
    review.allocationOn unpaidRecourse plotA == sums 40000 0 60000 ∧
    review.allocationOn unpaidRecourse plotB == sums 0 40000 60000 ∧
    review.allocationOn unpaidRecourse plotC == sums 0 40000 60000 ∧
    ([plotA,plotB,plotC].all (fun key => (review.remainingOn key).supported &&
      (review.remainingOn key).outcome == cents 60000 && (review.remainingOn key).eventAt == atPayment)) = true ∧
    ((review.claimFindings.filter (·.id == "1143-original-creditor-keeps-one-unpaid-personal-claim")).length == 1) = true := by decide +kernel

theorem actual_recourse_increases_the_transferred_paid_slice_on_only_its_own_parcel :
    review.allocationOn limitedRecourse plotA == sums 40000 0 60000 ∧
    review.allocationOn limitedRecourse plotB == sums 15000 25000 60000 ∧
    (review.allocationOn limitedRecourse plotC).isNone = true ∧
    review.allocationOn predecessorRecourse plotB == sums 25000 15000 60000 ∧
    review.allocationOn allPaidRecourse plotB == sums 40000 0 60000 ∧
    (review.remainingOn plotC).supported = true := by decide +kernel

theorem priority_is_linked_to_actual_acquisition_and_the_retained_mortgage_on_the_same_parcel :
    (review.priorityOn limitedRecourse plotA).supported = true ∧
    (review.priorityOn limitedRecourse plotB).supported = true ∧
    (review.priorityOn limitedRecourse plotB).eventAt = atPayment ∧
    (review.priorityOn unpaidRecourse plotB).guard.established false = true ∧
    openOnly (review.priorityOn limitedRecourse plotC).guard = true ∧
    (review.priorityOn limitedRecourse ⟨plotB.parcel,plotA.mortgage⟩).supported = false := by decide +kernel

theorem missing_or_foreign_recourse_does_not_certify_the_paid_slice_as_extinguished :
    (review.allocationOn wrongClaimRecourse plotB).isNone = true ∧
    (review.allocationOn wrongOwnerRecourse plotB).isNone = true ∧
    (review.allocationOn excessiveRecourse plotB).isNone = true ∧
    openOnly (review.priorityOn wrongOwnerRecourse plotB).guard = true ∧
    (review.remainingOn plotB).supported = true ∧
    (review.remainingOn omittedPlot).guard.established false = true ∧
    openOnly (({review with before.parcelsComplete := .unknown}).remainingOn omittedPlot).guard = true := by decide +kernel

theorem the_case_requires_the_original_creditor_and_actual_ownership_at_a_paid_historical_event :
    merelyOffered.scope.established false = true ∧
    openOnly unknownOwnership.scope = true ∧
    strangerReceiver.scope.established false = true ∧
    newerPortfolio.scope.established false = true ∧
    newerPortfolio.claimPasses.established = true ∧
    (sameOwnerOtherPlot.remainingOn plotB).supported = true ∧
    (sameOwnerOtherPlot.allocationOn unpaidRecourse plotB).isNone = true := by decide +kernel

theorem full_payment_and_partial_payment_enter_disjoint_paths :
    paidInFull.scope.established false = true ∧
    (MortgageOwnerSatisfaction.jointMortgageOnFullSatisfaction ownerCase paymentBasis partialPayment
      (⟨portfolio,.yes,.yes,[]⟩ : JointSettlementDocket)).all (fun b => !b.supported) = true ∧
    (MortgageOwnerSatisfaction.jointMortgageOnFullSatisfaction ownerCase paymentBasis paidInFull.payment
      (⟨portfolio,.yes,.yes,[]⟩ : JointSettlementDocket)).any (·.supported) = true := by decide +kernel

theorem debtors_personal_identity_controls_subrogation_independently_of_the_creditors_remainder_and_letter :
    ownerIsDebtor.claimPasses.established false = true ∧
    openOnly debtorUnknown.claimPasses = true ∧
    (ownerIsDebtor.allocationOn unpaidRecourse plotA).isNone = true ∧
    (ownerIsDebtor.remainingOn plotA).supported = true ∧
    (debtorUnknown.remainingOn plotA).supported = true ∧
    (byId (ownerIsDebtor.documentFindings letter) "1145-partial-payment-no-delivery-of-original-letter").established = true ∧
    (byId (review.documentFindings letter) "1145-partial-satisfaction-must-be-endorsed").established = true ∧
    (byId (review.documentFindings letter) "1145-letter-for-creation-of-partial-certificate").established = true := by decide +kernel

theorem incompatible_same_payment_recourse_evidence_leaves_only_its_own_paid_allocation_disputed :
    disputed (review.priorityOn wronglyTimedRecourse plotB).guard = true ∧
    disputed (review.priorityOn duplicateRecourse plotB).guard = true ∧
    review.allocationOn (limitedRecourse ++ limitedRecourse) plotB == sums 15000 25000 60000 ∧
    (review.priorityOn (limitedRecourse ++ limitedRecourse) plotB).supported = true ∧
    review.allocationOn duplicateRecourse plotA == sums 40000 0 60000 ∧
    (review.remainingOn plotB).supported = true := by decide +kernel

private def caseRecord (id description : String) (r : Review) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,r.owner.mortgage.asOf.tick?,[],[
    "Dieser Fall betrifft den Zeitraum unmittelbar nach der bezeichneten Teilzahlung. Spätere Ablösungen werden gesondert geprüft.",
    "Mehrere Grundstücke sichern dieselbe Restforderung. Eigenständige weitere Ersatzgründe sind nur bei einzeln zugeordneter Akte auswertbar."]⟩

private def parcelAndClaimCase (id description : String) (r : Review) (recourses : List ParcelRecourse) : PackageCase :=
  caseRecord id description r (r.claimFindings ++ r.parcelFindings recourses)

def package : Package := ⟨"joint-mortgage-partial-payment","Teilzahlung auf eine Gesamthypothek und verbleibende Sicherungen",[
  parcelAndClaimCase "HR1173-PARTIAL-NO-RECOURSE" "Mina zahlt 400 Euro auf 1.000 Euro. Ersatzansprüche für die beiden anderen Grundstücke sind ausdrücklich ausgeschlossen." review unpaidRecourse,
  parcelAndClaimCase "HR1173-PARTIAL-RECOURSE-150" "Zu B ist ein Anspruch auf Ersatz von 150 Euro aus genau dieser Teilzahlung belegt. Zu C bleibt Ersatz ungeklärt." review limitedRecourse,
  parcelAndClaimCase "HR1173-PARTIAL-RECOURSE-PREDECESSOR" "Ein Anspruch auf 250 Euro gegen die rechtlich einschlägige Rechtsvorgängerin für B ist belegt." review predecessorRecourse,
  parcelAndClaimCase "HR1173-ALL-OF-THE-PAID-PART-IS-COVERED-ON-B" "Für B deckt der Ersatzanspruch den ganzen gezahlten Teil von 400 Euro. Der beim Gläubiger verbleibende Teil ist weiterhin gesichert." review allPaidRecourse,
  parcelAndClaimCase "HR1173-RECOURSE-FOR-ANOTHER-CLAIM" "Ein Ersatzbeleg für ein anderes Darlehen trifft auf die nachgewiesene Teilzahlung an die Bank." review wrongClaimRecourse,
  parcelAndClaimCase "HR1173-RECOURSE-FOR-A-DIFFERENT-OWNER" "Die Ersatzakte zur Hypothek auf B bezeichnet die Eigentümerin eines anderen Grundstücks." review wrongOwnerRecourse,
  parcelAndClaimCase "HR1173-RECOURSE-SAME-PAYMENT-ID-OTHER-TIME" "Die Ersatzakte und der Zahlungsvorgang führen für dieselbe Kennung verschiedene Tage." review wronglyTimedRecourse,
  parcelAndClaimCase "HR1173-RECOURSE-OPPOSED-REVIEWS" "Für B liegt einerseits ein bestätigter Ersatzanspruch vor. Für denselben Vorgang wird er andererseits vollständig ausgeschlossen." review duplicateRecourse,
  parcelAndClaimCase "HR1173-IDENTICAL-RECOURSE-COPIES-COUNT-ONCE" "Zwei übereinstimmende Kopien belegen denselben Ersatzanspruch von 150 Euro für B."
    review (limitedRecourse ++ limitedRecourse),
  parcelAndClaimCase "HR1173-FULL-PAYMENT-USES-SEPARATE-ROUTE" "Die 1.000 Euro sind insgesamt bezahlt. Die eingestellte Fallprüfung für eine Teilzahlung greift nicht ein." paidInFull [],
  parcelAndClaimCase "HR1173-PAYMENT-ONLY-OFFERED" "Die Eigentümerin hat 400 Euro angeboten. Es ist ausdrücklich keine Zahlung mit Wirkung auf diese Forderung bewirkt." merelyOffered [],
  parcelAndClaimCase "HR1173-ACTUAL-OWNERSHIP-OPEN" "Zahlung und Eintrag sind vorhanden. Die materielle Eigentümerstellung der zahlenden Person am Zahlungstag ist noch offen." unknownOwnership [],
  parcelAndClaimCase "HR1173-PAYMENT-TO-FALSE-CREDITOR" "Der Zahlungsempfänger ist eine andere Person als der feststehende ursprüngliche Gläubiger." strangerReceiver [],
  parcelAndClaimCase "HR1173-AFTER-PAYMENT-PORTFOLIO" "Der eingereichte dingliche Bestand bildet eine erst nach der Teilzahlung liegende Zeit ab. Die unabhängige Prüfung des Forderungsübergangs kann weiter auf dem früheren Zahlungsbeleg beruhen." newerPortfolio [],
  parcelAndClaimCase "HR1173-SAME-OWNER-ON-ANOTHER-PARCEL" "A und B gehören derselben zahlenden Person. Der beim Gläubiger verbliebene Teil wird für beide Grundstücke ausgewiesen." sameOwnerOtherPlot unpaidRecourse,
  caseRecord "HR1173-OWNER-IS-PERSONAL-DEBTOR" "Die Eigentümerin ist selbst persönlich verpflichtet. Teilzahlung, Restforderung und Hypothekenbrief werden getrennt geprüft."
    ownerIsDebtor (ownerIsDebtor.claimFindings ++ ownerIsDebtor.parcelFindings unpaidRecourse ++ ownerIsDebtor.documentFindings letter),
  parcelAndClaimCase "HR1173-OWNER-DEBTOR-SCOPE-UNPROVED" "Die Rolle des persönlichen Schuldners im Zahlungsvorgang ist rechtlich ungeklärt. Die belegten Restbeträge bleiben separat sichtbar." debtorUnknown [],
  caseRecord "HR1173-PARTIAL-PAYMENT-MORTGAGE-LETTER" "Für die tatsächlich bewirkte Teilzahlung der Hauptforderung ist der Hypothekenbrief belegt. Ein zuständiges Notariat ist für die Herstellung des Teilbriefs bestimmt."
    review (review.documentFindings letter)
]⟩

end GermanLegalLean.BGB.JointMortgagePartialPaymentCases
