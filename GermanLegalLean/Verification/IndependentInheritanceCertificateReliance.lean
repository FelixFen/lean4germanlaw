import GermanLegalLean.Statutes.BGB.InheritanceCertificateReliance

namespace GermanLegalLean.Verification.IndependentInheritanceCertificateReliance

open GermanLegalLean GermanLegalLean.BGB
open InheritanceCertificates InheritanceCertificateReliance
open PerformanceBreach (Occurrence)
open Std.Internal (mkRat)

set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def event (id : String) (t : Tick) : Occurrence := ⟨id,t,.yes⟩

def estate : Estate := ⟨"Nachlassakte N-2366","Nachlass N","Nora","Nachlassgericht Nord",900,.yes,.yes⟩

def certificate : Certificate := ⟨estate,"Fassung E1",event "Gericht erteilt E1" 150,"Anton",
  .inheritance [⟨"Anton",.sole⟩],.estate,[],.yes,.yes⟩

def falseCertificate : ErrorReview := ⟨certificate.key,890,.personNamedButNotHeir "Anton" .yes⟩

def life (c : Certificate) : LifeOfCertificate := .noInvalidationFoundThroughout c.key estate.asOf .yes

def watch : Target := ⟨estate.caseId,estate.estate,"Uhr U1",.thing,"",.no⟩

def transaction : TrafficAct := ⟨estate,"Anton","Leila",event "Dingliche Einigung und Übergabe der Uhr" 420,
  watch,.actualEstate .yes,.acquiring .thing .yes,.yes,.yes⟩

def reliance (a : TrafficAct := transaction) (c : Certificate := certificate) (orders : List OrderEffect := []) : Reliance :=
  ⟨c,life c,a,⟨c.key,a.key,orders⟩,⟨c.key,a.key,.no,.noneKnownAfterExamination .yes⟩,none⟩

def confirmedDefect : Reliance := {reliance with knowledge := {reliance.knowledge with knowsRelevantDefectAtTheTransaction := .yes}}

def incompletePromise : TrafficAct := {transaction with direction := .merelyPromised}

def foreignTarget : TrafficAct := {transaction with objectBasis := .actualEstate .no}

def expresslyDomestic : Certificate := {certificate with scope := .domesticOnly}

def falseCourtDemand : JudicialReturnDemand := ⟨certificate.key,estate.probateCourt,
  event "Gericht verlangt konkret Rückgabe" 400,.yes,.yes⟩

def withDemand (d : JudicialReturnDemand) (atTransaction : Evidence) : Reliance :=
  {reliance with knowledge := {reliance.knowledge with judicialRecall := .withSpecifiedDemand d atTransaction}}

theorem ordinary_controls_separate_certificate_and_effective_acquisition :
    (falseCertificate.incorrect certificate defectSource).established = true ∧
    reliance.acquisition.established = true ∧ confirmedDefect.acquisition.established false = true ∧
    (withDemand falseCourtDemand .yes).acquisition.established false = true ∧
    (withDemand falseCourtDemand .no).acquisition.established = true ∧
    (reliance incompletePromise).acquisition.established false = true ∧
    (reliance foreignTarget).acquisition.established false = true ∧
    (reliance transaction expresslyDomestic).acquisition.established false = true := by decide +kernel

def aliasedTransaction : TrafficAct := {transaction with transaction := event certificate.issued.name 420}

theorem the_duplicated_court_and_transaction_event_is_disputed :
    aliasedTransaction.transaction.name = certificate.issued.name ∧
    aliasedTransaction.transaction.atTime = 420 ∧ certificate.issued.atTime = 150 ∧
    (reliance aliasedTransaction).acquisition.gaps.any (·.evidence == .disputed) = true := by decide +kernel

def onlyHalf : Certificate := {certificate with contents := .inheritance [⟨"Anton",.fractional (mkRat 1 2)⟩]}

def saleOfEntireThing : TrafficAct := {transaction with transaction := event "Anton allein veräußert die gesamte Nachlassuhr als solche" 420}

def together : Reliance :=
  let r := reliance saleOfEntireThing onlyHalf
  {r with sharedAuthority := some ⟨onlyHalf.key,saleOfEntireThing.key,.actingTogether ["Berta"] .yes⟩}

def foreignSharedAuthority : Reliance :=
  let r := reliance saleOfEntireThing onlyHalf
  {r with sharedAuthority := some ⟨onlyHalf.key,{saleOfEntireThing.key with subject := "Andere Uhr"},.actingTogether ["Berta"] .yes⟩}

theorem fractional_certificate_protection_requires_actual_authority_in_this_operation :
    ((onlyHalf.namedHeir "Anton").bind (·.share.statedFraction)) = some (mkRat 1 2) ∧
    (reliance saleOfEntireThing onlyHalf).acquisition.established = false ∧
    (reliance saleOfEntireThing onlyHalf).acquisition.established false = false ∧
    together.acquisition.established = true ∧
    foreignSharedAuthority.acquisition.established = false := by decide +kernel

def claim : Target := ⟨estate.caseId,estate.estate,"Zahlungsforderung F",.estateClaim,"",.yes⟩

def monetary (extent : PerformanceExtent) : TrafficAct := ⟨estate,"Anton","Leila",event "Leistungskennung P" 420,
  claim,.actualEstate .yes,.paying .yes extent,.yes,.yes⟩

def restricted : Restriction := ⟨.estateExecutor,"Aufgabe des Vollstreckers zur Forderung F",
  "Elma","Empfang nur der zehn zusammen erfassten offenen Raten, nicht der einzelnen festgelegten ersten Rate"⟩

def restrictedCertificate : Certificate := {certificate with orders := [restricted]}

def reviewed30 : Reliance := reliance (monetary (.money 3000 "EUR" "genau erste Rate")) restrictedCertificate [⟨restricted,.no⟩]

def reviewed300 : Reliance := reliance (monetary (.money 30000 "EUR" "alle zehn Raten")) restrictedCertificate [⟨restricted,.yes⟩]

def unreviewed300 : Reliance := {reviewed30 with act := monetary (.money 30000 "EUR" "alle zehn Raten")}

def zeroAsPositive : Reliance := reliance (monetary (.money 0 "EUR" "Keine Leistung"))

theorem an_explicit_payment_extent_prevents_scope_reuse_for_a_larger_amount :
    (reviewed30.act.key == unreviewed300.act.key) = false ∧ reviewed30.performance.established = true ∧
    reviewed300.performance.established false = true ∧ unreviewed300.performance.established = false ∧
    zeroAsPositive.performance.established false = true := by decide +kernel

def laterDemand : JudicialReturnDemand := {falseCourtDemand with sent := event "Rückgabeverlangen erst nach Erwerb" 450}

theorem positive_knowledge_of_the_same_future_demand_is_disputed :
    (withDemand laterDemand .yes).acquisition.established = false ∧
    (withDemand laterDemand .yes).acquisition.established false = false ∧
    (withDemand laterDemand .yes).acquisition.gaps.any (·.evidence == .disputed) = true := by decide +kernel

def changeOfPerformancePlace : TrafficAct := ⟨estate,"Anton","Leila",event "Rechtsgestaltender Vertrag über Leistungsort" 423,
  claim,.actualEstate .yes,.otherwiseDisposing "Leistungsort unmittelbar und wirksam an der Forderung verändert" .yes .yes,.yes,.yes⟩

def outsideClassificationDenied : TrafficAct := {changeOfPerformancePlace with
  direction := .otherwiseDisposing "Erlass, der in den Tatbestand des § 2366 fällt" .yes .no}

theorem other_disposition_and_promise_are_separate :
    (reliance changeOfPerformancePlace).disposition.established = true ∧
    (reliance changeOfPerformancePlace).performance.established false = true ∧
    (reliance outsideClassificationDenied).disposition.established false = true ∧
    (reliance {changeOfPerformancePlace with direction := .merelyPromised}).disposition.established false = true :=
  by decide +kernel

#print axioms ordinary_controls_separate_certificate_and_effective_acquisition
#print axioms the_duplicated_court_and_transaction_event_is_disputed
#print axioms fractional_certificate_protection_requires_actual_authority_in_this_operation
#print axioms an_explicit_payment_extent_prevents_scope_reuse_for_a_larger_amount
#print axioms positive_knowledge_of_the_same_future_demand_is_disputed
#print axioms other_disposition_and_promise_are_separate

end GermanLegalLean.Verification.IndependentInheritanceCertificateReliance
