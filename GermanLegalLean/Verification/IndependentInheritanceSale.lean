import GermanLegalLean.Statutes.BGB.InheritanceSaleAgreement

namespace GermanLegalLean.Verification.IndependentInheritanceSale

open GermanLegalLean GermanLegalLean.BGB
open InheritanceSaleAgreement
open PerformanceBreach (Occurrence)
open Std.Internal (mkRat)

set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def estate : IntestateSuccession.Context := ⟨"Erbschaftskauf E-N","Nachlass der nachweislich verstorbenen Nora",
  "Nora","Nachlass N",100,900,.yes,.yes,.no⟩

def event (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩

def agreement : Agreement := ⟨estate,"Urkunde U-2371","Sam","Ari",.entireVestedEstate,.sale,
  event "Abschluss des konkreten Kaufs" 300,event "Eigenständig nachgewiesener Erbfall Noras" 100,
  .inheritedByDisposition "Bezeichnetes Testament N" "Erbeinsetzung Sam" .yes,.yes,.yes,.yes⟩

def recording (c : Agreement) : FormRecord := ⟨c.key,"Niederschrift G1",event "Beurkundete Verkäufererklärung" 294,
  event "Beurkundete Käufererklärung" 295,{declarations := .bilateral {} {},jointNotarialRecording := .yes},.yes⟩

def assessed (c : Agreement := agreement) : Review := ⟨c,.recorded (recording c)⟩

def actualHeirMissing : Agreement :=
  let deniedTitle := Title.inheritedByDisposition "Wirksam geprüftes Testament N" "Einsetzung Sams ausdrücklich widerlegt" .no
  {agreement with title := deniedTitle}

def courtForm : Review :=
  let r := recording agreement
  let f : Form.Facts := {
    declarations := .bilateral {} {}
    jointNotarialRecording := .no
    judicialSettlement := .yes
    declarationsInProtocol := .yes
    protocolMeetsZPO := .yes }
  {assessed with form := .recorded {r with evidence := f}}

def privateForm : Review := {assessed with form := .onlyPrivateWriting}

def individualAsset : Review := assessed {agreement with subject := .assetOnly "Nachlassuhr U"}

def futureEstateSale : Review := assessed {agreement with subject := .futureExpectedEstate}

theorem statutory_notarial_path_and_obligation_are_independent_of_actual_legal_title :
    assessed.valid.established = true ∧ courtForm.valid.established = true ∧
    privateForm.valid.established false = true ∧ individualAsset.valid.established false = true ∧
    futureEstateSale.valid.established false = true ∧
    (actualHeirMissing.vestedInheritance saleSource).established false = true ∧
    (assessed actualHeirMissing).valid.established = true := by decide +kernel

def earlierPurchase (atTime : Tick) : Agreement :=
  let oldTitle := Title.acquiredUnderEarlierAgreement (event "Vollzug des früheren Erwerbs" atTime) "Vertrag über früheren Kauf E5" .yes
  {agreement with title := oldTitle}

theorem purchase_from_a_prior_contract_acquirer_requires_a_separate_route :
    ((earlierPurchase 222).previouslyAcquired saleSource).established = true ∧
    ((earlierPurchase 91).previouslyAcquired saleSource).established false = true ∧
    ((earlierPurchase 222).vestedInheritance saleSource).established false = true ∧
    (earlierPurchase 222).ordinaryPurchase.established false = true ∧
    (earlierPurchase 91).ordinaryPurchase.established false = true := by decide +kernel

def preexistingGain : Benefit := ⟨agreement.key,"Entlastung vom Vermächtnis V",
  event "Rechtlich festgestellter Wegfall vor dem Kauf" 221,.legacyLapse "V" .yes,.yes⟩

def laterGain : Benefit := {preexistingGain with event := event "Rechtlich festgestellter Wegfall nach dem Kauf" 407}

def aliasGain : Benefit := {preexistingGain with event := event agreement.agreedAt.name 407}

theorem buyer_gets_the_preexisting_gain_from_the_sale_and_requires_distinct_event_identity :
    (preexistingGain.forBuyer assessed).established = true ∧
    preexistingGain.event.atTime = 221 ∧ (preexistingGain.finding assessed).eventAt = some 300 ∧
    (laterGain.finding assessed).eventAt = some 407 ∧
    (aliasGain.forBuyer assessed).gaps.any (·.evidence == .disputed) = true := by decide +kernel

def forFamilyPictures : Part := ⟨agreement.key,"Fotoalbum F",.familyPictures .yes,none,.noClearCoverageAfterInterpretation⟩

def familyFutureMarker : Part := {forFamilyPictures with occurred := some ⟨"Noch nicht belegte Zukunftsnotiz",991,.unknown⟩}

def laterCoheirShare : Part := ⟨agreement.key,"Zusätzlicher Erbteil T nach Wegfall von Toni",.laterCoheirLapse "Toni" .yes,
  some (event "Tatsächlicher zusätzlicher Anfall aus Tonis Wegfall" 430),.noClearCoverageAfterInterpretation⟩

def wrongAsOf : Part := {laterCoheirShare with occurred := some (event "Schon vor Abschluss angefallener Anteil" 290)}

theorem the_default_for_family_papers_has_the_contractual_effective_time :
    (forFamilyPictures.presumptivelyRemains assessed).established = true ∧
    (familyFutureMarker.presumptivelyRemains assessed).established = true ∧
    (familyFutureMarker.finding assessed).eventAt = some 300 ∧ familyFutureMarker.occurred.map (·.atTime) = some 991 ∧
    (laterCoheirShare.finding assessed).eventAt = some 430 ∧
    (wrongAsOf.presumptivelyRemains assessed).established false = true := by decide +kernel

def subjectCannotBeOwnCoheir : Benefit := ⟨agreement.key,"Bezeichnete Ausgleichungspflicht",
  event "Belegte Datumsmarke des Vorteils" 410,.coheirEqualization estate.decedent "Konkrete Ausgleichungspflicht" .yes,.yes⟩

def subjectCannotDropAsOwnCoheir : Part := {laterCoheirShare with basis := .laterCoheirLapse estate.decedent .yes}

theorem the_contract_branches_require_a_person_other_than_the_decedent :
    estate.decedent = "Nora" ∧
    (subjectCannotBeOwnCoheir.forBuyer assessed).established false = true ∧
    (subjectCannotDropAsOwnCoheir.presumptivelyRemains assessed).established false = true := by decide +kernel

def sequential (secondTime : Tick) : Review :=
  let r := recording agreement
  let f : Form.Facts := {
    declarations := .bilateral {} {}
    jointNotarialRecording := .no
    judicialSettlement := .no
    recordedOffer := .yes
    offerRecordedAt := some 294
    recordedAcceptance := .yes
    acceptanceRecordedAt := some secondTime }
  {assessed with form := .recorded {r with evidence := f}}

theorem individually_notarized_offer_and_acceptance_require_their_exact_record_times :
    (sequential 295).valid.established = true ∧
    (sequential 296).valid.established false = true := by decide +kernel

#print axioms individually_notarized_offer_and_acceptance_require_their_exact_record_times
#print axioms statutory_notarial_path_and_obligation_are_independent_of_actual_legal_title
#print axioms purchase_from_a_prior_contract_acquirer_requires_a_separate_route
#print axioms buyer_gets_the_preexisting_gain_from_the_sale_and_requires_distinct_event_identity
#print axioms the_default_for_family_papers_has_the_contractual_effective_time
#print axioms the_contract_branches_require_a_person_other_than_the_decedent

end GermanLegalLean.Verification.IndependentInheritanceSale
