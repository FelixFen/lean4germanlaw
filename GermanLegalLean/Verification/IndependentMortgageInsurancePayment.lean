import GermanLegalLean.Statutes.BGB.MortgageInsurancePledgedClaim

namespace GermanLegalLean.Verification.IndependentMortgageInsurancePayment

open GermanLegalLean.BGB

open MortgageAdditionalCollateral (InsuranceClaim Event)
open MortgageEstablishmentAndScope (Money MortgageRef)
open PledgedClaimCollection (Readiness MaturityRecord CollectionLimit CollectionRequest TenderRecipient Issue)
open MortgageInsurancePledgedClaim
open AvoidanceGrounds (Moment Observation)
open Std.Time

def atDay (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2026 11 d,0⟩

def event (label : String) (d : Day.Ordinal) : Event :=
  ⟨label,.occurred (atDay d),.yes⟩

def bank := "Nordbank · besicherte Kreditposition F99"
def borrower := "Leona Li · Eigentümerin"
def insurer := "Schadenversicherer H25"
def security : MortgageRef :=
  ⟨"Konkrete Hypothek H8",⟨"Dresden Grundstück Flur 320",.land⟩,borrower,bank,
    "Gesicherte Rückzahlungsforderung F99",.yes,atDay 30⟩

def claim : InsuranceClaim :=
  { position := ⟨⟨security,.occurred (atDay 2),.yes,.yes⟩,"Geschäftsversicherung G-Zahlung 91",insurer,borrower,
        event "Versicherungsforderung für diesen konkreten Schaden fällig" 8,.yes⟩
    insuredThing := ⟨"Versichertes Lagergebäude auf Flur 320",.other⟩
    kind := .building
    underMortgage := .yes
    policy := "Gebäudepolice G27"
    insuranceValidForThisThing := .yes
    protectedPerson := borrower
    protectedRole := .owner
    protectedRoleEstablished := .yes
    loss := event "Bestätigter Gebäudeschaden am Lager G27" 6
    restoration := ⟨none,.yes⟩ }

def act : Event := event "Tatsächlicher Zahlungsvorgang zur Police G27" 11

def preBenchmark : MortgageInsurancePledgedClaim.Review :=
  let k : PledgesOnRightsEstablishment.RightPledgeKey :=
    ⟨security.id,claim.position.id,security.securedClaim,"Genau der gesamte bezeichnete Anspruch der Gebäudepolice"⟩
  ⟨claim,act,"Genau der gesamte bezeichnete Anspruch der Gebäudepolice",⟨k,act.occurred,.yes,none⟩,⟨[],[],.yes,.yes⟩,[],.yes⟩

def relevantAgreements (r : MortgageInsurancePledgedClaim.Review) : List PledgedClaimCollection.AgreementAssessment :=
  [.jointTender,.soleTender,.collection,.assignment].map fun q =>
    ⟨r.key,r.act.occurred,q,.noDifferentAgreement .yes⟩

def before : MortgageInsurancePledgedClaim.Review :=
  {preBenchmark with agreements := relevantAgreements preBenchmark}

def mature : MaturityRecord :=
  ⟨before.key,security.securedClaim,bank,act.occurred,.occurred (atDay 10),.full,.yes,.original .yes⟩

def after : MortgageInsurancePledgedClaim.Review :=
  {before with readiness := ⟨before.key,act.occurred,.no,some mature⟩}

def legalLimit : CollectionLimit := ⟨before.key,act.occurred,⟨90000,"EUR"⟩,⟨40000,"EUR"⟩,.yes⟩

def payout (r : MortgageInsurancePledgedClaim.Review) (recipient : TenderRecipient) (n : Nat) : PaymentReview :=
  ⟨⟨r.key,r.act.id,insurer,r.act.occurred,recipient,.yes,some ⟨n,"EUR"⟩⟩,some legalLimit,.yes,.no,[],.yes⟩

def collection (r : MortgageInsurancePledgedClaim.Review) (n : Nat) : Collection :=
  ⟨⟨r.key,r.act.id,bank,insurer,r.act.occurred,some ⟨n,"EUR"⟩,some legalLimit,.yes⟩,.yes⟩

def isOpen (g : Guard) : Bool := !g.established && !g.established false

def notYetConfirmedPayment : PaymentReview :=
  {(payout before (.joint bank borrower .yes) 30000) with actualPaymentMadeForThisExtent := .unknown}

theorem joint_performance_before_the_secured_debts_maturity_is_distinct_from_true_payment :
    ((payout before (.joint bank borrower .yes) 30000).hasEffectAgainstMortgage before).established = true ∧
    ((payout before (.sole borrower) 30000).hasEffectAgainstMortgage before).established false = true ∧
    ((payout before (.joint bank "Fremder Empfänger" .yes) 30000).hasEffectAgainstMortgage before).established false = true ∧
    isOpen (notYetConfirmedPayment.hasEffectAgainstMortgage before) = true := by
  decide +kernel

theorem matured_mortgage_is_distinguished_from_policy_due_date_and_caps_monetary_collection :
    ((collection after 40000).maximum after).map Money.units = some 40000 ∧
    ((collection after 75000).maximum after).isNone = true ∧
    ((collection before 40000).applies before).established false = true ∧
    ((payout after (.sole bank) 40000).hasEffectAgainstMortgage after).established = true ∧
    ((payout after (.sole bank) 40001).hasEffectAgainstMortgage after).established false = true := by
  decide +kernel

def latePolicy : MortgageInsurancePledgedClaim.Review :=
  {after with insurance.position.due.occurred := .occurred (atDay 15)}

def permittedEarlyPayment : PaymentReview :=
  {(payout latePolicy (.sole bank) 40000) with separatelyPermittedEarlyPayment := .yes}

theorem not_yet_due_insurance_claim_can_be_distinct_from_a_matured_secured_debt :
    ((collection latePolicy 40000).applies latePolicy).established false = true ∧
    ((payout latePolicy (.sole bank) 40000).hasEffectAgainstMortgage latePolicy).established false = true ∧
    (permittedEarlyPayment.hasEffectAgainstMortgage latePolicy).established = true := by
  decide +kernel

def visibility : KnowledgeReview :=
  ⟨security.id,claim.position.id,insurer,act,.yes,.yes⟩

theorem knowledge_rule_concerns_this_register_entry_this_act_and_this_insurer :
    (visibility.ignoranceBar before).established = true ∧
    ({visibility with visibleInTheLandRegisterAtThisTime := .no}.ignoranceBar before).established false = true ∧
    isOpen ({visibility with act.occurred := .occurred (atDay 20)}.ignoranceBar before) = true ∧
    isOpen ({visibility with mortgage := "Hypothek H9 am Nachbargrundstück"}.ignoranceBar before) = true := by
  decide +kernel

def dueAndPaymentShareId : MortgageInsurancePledgedClaim.Review :=
  {before with insurance.position.due.id := before.act.id}

def aliasedPayout : PaymentReview := payout dueAndPaymentShareId (.joint bank borrower .yes) 20000

theorem the_separated_due_date_and_payment_with_a_confirmed_common_id_are_disputed :
    (aliasedPayout.hasEffectAgainstMortgage dueAndPaymentShareId).established = false ∧
    (aliasedPayout.hasEffectAgainstMortgage dueAndPaymentShareId).gaps.any (·.evidence == .disputed) = true := by
  decide +kernel

theorem a_zero_cent_amount_is_refuted_and_a_missing_amount_is_open :
    ((payout before (.joint bank borrower .yes) 0).hasEffectAgainstMortgage before).established false = true ∧
    isOpen ({(payout before (.joint bank borrower .yes) 30000) with tender.amount := none}.hasEffectAgainstMortgage before) = true := by
  decide +kernel

def restorationReceipt (r : MortgageInsurancePledgedClaim.Review) (conforms : Evidence) : PaymentReview :=
  let payment : MortgageAdditionalCollateral.Payment := ⟨r.act,r.insurance.position.id,insurer,borrower,.yes⟩
  let clauses : MortgageAdditionalCollateral.RestorationPayment :=
    ⟨r.insurance,payment,"Ausschließliche belegte Wiederherstellungsklausel G27/11",.yes,conforms⟩
  let actual := payout r (.sole borrower) 40000
  {actual with special := [.restoration clauses ⟨40000,"EUR"⟩]}

def directRestorationPayment : PaymentReview := restorationReceipt before .yes

def lossAndPaymentShareId : MortgageInsurancePledgedClaim.Review :=
  {before with insurance.loss.id := before.act.id}

theorem legal_restoration_receipt_has_its_own_distinct_rule_of_effect :
    (directRestorationPayment.hasEffectAgainstMortgage before).established = true ∧
    (directRestorationPayment.generalJoint before).established false = true ∧
    ((restorationReceipt before .no).hasEffectAgainstMortgage before).established false = true := by
  decide +kernel

theorem the_restoration_route_respects_the_disputed_identity_of_loss_and_payment :
    lossAndPaymentShareId.active.gaps.any (·.evidence == .disputed) = true ∧
    ((restorationReceipt lossAndPaymentShareId .yes).hasEffectAgainstMortgage lossAndPaymentShareId).established = false ∧
    ((restorationReceipt lossAndPaymentShareId .yes).hasEffectAgainstMortgage lossAndPaymentShareId).gaps.any
      (·.evidence == .disputed) = true := by
  decide +kernel

#print axioms joint_performance_before_the_secured_debts_maturity_is_distinct_from_true_payment
#print axioms matured_mortgage_is_distinguished_from_policy_due_date_and_caps_monetary_collection
#print axioms not_yet_due_insurance_claim_can_be_distinct_from_a_matured_secured_debt
#print axioms knowledge_rule_concerns_this_register_entry_this_act_and_this_insurer
#print axioms the_separated_due_date_and_payment_with_a_confirmed_common_id_are_disputed
#print axioms a_zero_cent_amount_is_refuted_and_a_missing_amount_is_open
#print axioms legal_restoration_receipt_has_its_own_distinct_rule_of_effect
#print axioms the_restoration_route_respects_the_disputed_identity_of_loss_and_payment

end GermanLegalLean.Verification.IndependentMortgageInsurancePayment
