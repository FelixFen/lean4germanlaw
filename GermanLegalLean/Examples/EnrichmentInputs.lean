import GermanLegalLean.Statutes.BGB.EnrichmentScope

namespace GermanLegalLean.Examples.EnrichmentInputs

open BGB
open EnrichmentClaims (Review Benefit BenefitKey BenefitKind AgreedPurpose PurposeResult GroundLoss)
open EnrichmentDefences (RecoveryReview Fulfillment)
open EnrichmentScope (RestitutionBasis)
open SuretyAgreement (PrincipalKey)
open PerformanceBreach (Occurrence)

def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
def asOf : Tick := 90
def openGuard (guard : Guard) : Bool := !guard.established && !guard.established false
def key : BenefitKey := ⟨"Zuwendung U19","Mietmaschine U19","Sana","Timo"⟩
def paid : Occurrence := event "U19 bewirkt" 40
def received : Occurrence := event "U19 zugeflossen" 45
def intended := "Im Vertrag festgelegter Erwerb der Baulizenz U19"
def title := "Ursprünglicher Rechtsgrund U19"

def makeReview (key : BenefitKey) (kind : BenefitKind) (made received : Occurrence)
    (noGround : Evidence := .no) : Review :=
  let transfer : EnrichmentClaims.Performance := ⟨key,made,key.claimant,key.recipient,.yes,.yes,.yes⟩
  ⟨⟨key,kind,received,.yes,.yes⟩,.actOfPerformance transfer,⟨key,title,received.atTime,noGround⟩,none,none⟩

def recovery (r : Review) (made : Occurrence) : RecoveryReview :=
  let key := r.benefit.key
  let debt : PrincipalKey := ⟨"Bezeichnete Forderung aus " ++ key.exchange,key.exchange,key.recipient,key.claimant⟩
  let fulfillment : Fulfillment := ⟨⟨key,debt,made,.yes⟩,.yes⟩
  ⟨r,fulfillment,⟨debt,made.atTime,.no,.unknown⟩,⟨fulfillment.link,.performance,⟨debt,made.name,made.atTime,.no⟩,.yes⟩,
    ⟨debt,.no,.unknown,.unknown⟩,⟨key,debt,key.claimant,made.atTime,.no,.yes⟩,⟨key,debt,made.atTime,.no,.no⟩,
    ⟨key,intended,.no,made.atTime,.no⟩,⟨key,intended,event "Unabhängig vom Erfolg beobachteter Vorgang" 52,
      key.claimant,.no,.no,.unknown,.unknown⟩⟩

def simple : Review := makeReview key .physicalThing paid received
def initialBasis : RestitutionBasis := .enrichment (recovery simple paid) .initialPerformance
def failure : Occurrence := event "Bezweckter Erfolg endgültig ausgeblieben" 64
def purposeReview : Review := {simple with agreedPurpose := some (
  ⟨key,intended,event "Rechtlich vereinbarter konkreter Erfolg" 35,.yes,.yes,.unknown⟩,
  ⟨key,intended,failure,.yes,.unknown⟩)}
def failureBasis : RestitutionBasis := .enrichment (recovery purposeReview paid) .failedPurpose
def loss : GroundLoss := ⟨key,title,event "Ursprünglicher Rechtsgrund weggefallen" 66,.yes,.unknown,.no⟩
def lossReview : Review := {simple with initial.effectiveLegalGroundEstablished := .yes,groundLoss := some loss}
def lossBasis : RestitutionBasis := .enrichment (recovery lossReview paid) .subsequentLoss

end GermanLegalLean.Examples.EnrichmentInputs
