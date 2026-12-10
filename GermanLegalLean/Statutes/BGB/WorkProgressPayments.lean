import GermanLegalLean.Statutes.BGB.WorkContracts

namespace GermanLegalLean.BGB.WorkProgressPayments

open WorkContracts
open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)

abbrev valueSource := "bgb.632a.1.1.progress-payment-for-value-of-work-due-and-performed"
abbrev withholdingSource := "bgb.632a.1.2.appropriate-withholding-for-nonconforming-work"
abbrev burdenSource := "bgb.632a.1.3.contractor-proves-conformity-until-acceptance"
abbrev proportionSource := "bgb.632a.1.4.corresponding-section-641-paragraph-3"
abbrev statementSource := "bgb.632a.1.5.itemization-permitting-prompt-and-reliable-review"
abbrev materialsSource := "bgb.632a.1.6.necessary-materials-or-components-and-customers-choice"
abbrev paymentPromiseSource := "bgb.632a.2.1.guarantee-or-payment-promise-of-qualified-institution"

structure ComponentRef where
  work : WorkRef
  id : String
  deriving Repr, BEq

inductive MaterialStatus where
  | delivered (arrival : Observation) (forThisWork : Evidence)
  | individuallyMadeAndOffered (availability : Observation) (speciallyManufactured : Evidence)
      (availableForTheCustomer : Evidence)
  | unknown | disputed
  deriving Repr

def MaterialStatus.ready (s : MaterialStatus) (r : Review) : Guard :=
  match s with
  | .delivered arrival belongs => .all [
    arrival.seen r.asOf "Stoffe oder Bauteile sind für dieses Werk angeliefert" [materialsSource],
    r.onOrAfterConclusion arrival materialsSource,
    fact materialsSource "Die Lieferung betrifft die bezeichnete Werkleistung" belongs]
  | .individuallyMadeAndOffered availability manufactured available => .all [
    availability.seen r.asOf "Eigens angefertigte Stoffe oder Bauteile sind bereitgestellt" [materialsSource],
    r.onOrAfterConclusion availability materialsSource,
    fact materialsSource "Stoff oder Bauteil wurde gerade hierfür eigens angefertigt" manufactured,
    fact materialsSource "Die Ware ist für den Besteller tatsächlich bereitgestellt" available]
  | .unknown => gap materialsSource "Anlieferung oder besondere Anfertigung und Bereitstellung sind geprüft"
  | .disputed => fact materialsSource "Bereitstellung der bezeichneten Stoffe oder Bauteile ist streitig" .disputed

inductive CustomerChoice where
  | ownership | security | unknown | disputed
  deriving Repr

inductive FinancialIssuer where
  | creditInstitution | creditInsurer | other | unknown | disputed
  deriving Repr

def FinancialIssuer.qualifies : FinancialIssuer → Guard
  | .creditInstitution | .creditInsurer => fact paymentPromiseSource "Aussteller ist Kreditinstitut oder Kreditversicherer" .yes
  | .other => fact paymentPromiseSource "Aussteller ist Kreditinstitut oder Kreditversicherer" .no
  | .unknown => gap paymentPromiseSource "Aussteller ist rechtlich eingeordnet"
  | .disputed => fact paymentPromiseSource "Einordnung des Ausstellers ist streitig" .disputed

inductive InstrumentKind where
  | guarantee | otherPaymentPromise
  deriving Repr

structure FinancialSecurity where
  component : ComponentRef
  instrument : String
  kind : InstrumentKind
  issuer : String
  issuerKind : FinancialIssuer
  beneficiary : String
  furnished : Observation
  permittedToOperateWithinGermanScope : Evidence := .unknown
  securesThatComponentAdequately : Evidence := .unknown
  deriving Repr

def FinancialSecurity.qualifies (s : FinancialSecurity) (k : ComponentRef) (r : Review) : Guard := .all [
  r.inCase k.work paymentPromiseSource,
  .check "Zahlungsversprechen ist demselben Bauteil und dem richtigen Besteller zugeordnet"
    (s.component == k && s.beneficiary == r.ref.customer && !s.instrument.isEmpty && !s.issuer.isEmpty),
  s.furnished.seen r.asOf
    (match s.kind with | .guarantee => "Garantie ist gestellt" | .otherPaymentPromise => "Sonstiges Zahlungsversprechen ist gestellt")
    [paymentPromiseSource],
  s.issuerKind.qualifies,
  fact paymentPromiseSource "Aussteller ist im Geltungsbereich des BGB zum Geschäftsbetrieb befugt"
    s.permittedToOperateWithinGermanScope,
  fact materialsSource "Das Instrument sichert genau die bezeichneten Stoffe oder Bauteile entsprechend"
    s.securesThatComponentAdequately]

inductive Assurance where
  | ownershipTransferred (toCustomer : Observation) (legalTransferOfThisComponent : Evidence)
  | financialSecurity (security : FinancialSecurity)
  | otherLegalSecurity (description : String) (provided : Observation) (adequatelySecuresThisComponent : Evidence)
  | unknown | disputed
  deriving Repr

structure Material where
  ref : ComponentRef
  necessaryForWork : Evidence := .unknown
  status : MaterialStatus
  choice : CustomerChoice
  assurance : Assurance
  deriving Repr

def Material.customerChoiceFulfilled (m : Material) (r : Review) : Guard :=
  match m.choice,m.assurance with
  | .ownership,.ownershipTransferred transfer legal => .all [
    transfer.seen r.asOf "Eigentum an den bezeichneten Stoffen oder Bauteilen ist übertragen" [materialsSource],
    fact materialsSource "Eigentum ging nach Wahl des Bestellers auf diesen über" legal]
  | .security,.financialSecurity s => s.qualifies m.ref r
  | .security,.otherLegalSecurity title provided adequate => .all [
    .check "Die andere entsprechende Sicherheit ist bezeichnet" !title.isEmpty,
    provided.seen r.asOf "Die gewählte Sicherheit ist geleistet" [materialsSource],
    fact materialsSource "Die konkrete Sicherheit deckt die bezeichneten Stoffe oder Bauteile entsprechend" adequate]
  | .disputed,_ | _,.disputed => fact materialsSource "Wahl des Bestellers oder Erfüllung seiner Wahl ist streitig" .disputed
  | .unknown,_ | _,.unknown => gap materialsSource "Die Bestellerwahl und deren tatsächliche Erfüllung sind festgestellt"
  | _,_ => fact materialsSource "Übertragung oder Sicherheit entspricht der Wahl des Bestellers" .no

def Material.eligible (m : Material) (k : ComponentRef) (r : Review) : Guard := .all [
  r.inCase m.ref.work materialsSource,
  .check "Materialbefund betrifft dieselbe bezifferte Position" (m.ref == k),
  fact materialsSource "Es handelt sich um für dieses Werk erforderliche Stoffe oder Bauteile" m.necessaryForWork,
  m.status.ready r,m.customerChoiceFulfilled r]

inductive Rendered where
  | performance (event : Observation) (renderedByContractor : Evidence)
  | material (m : Material)
  | unknown | disputed
  deriving Repr

structure Position where
  ref : ComponentRef
  contractuallyDue : Evidence := .unknown
  rendered : Rendered
  assessedValueCents : Datum Nat
  valueCorrespondsToThisPosition : Evidence := .unknown
  conformsToContract : Evidence := .unknown
  deriving Repr

def Position.renderedAt (p : Position) : Option Moment :=
  match p.rendered with
  | .performance event _ => event.when?
  | .material material =>
    match material.status with
    | .delivered arrival _ => arrival.when?
    | .individuallyMadeAndOffered available _ _ => available.when?
    | .unknown | .disputed => none
  | .unknown | .disputed => none

def Position.eligible (p : Position) (r : Review) : Guard := .all [
  r.inCase p.ref.work valueSource,
  .check "Abzurechnende Leistungsposition ist bestimmt" !p.ref.id.isEmpty,
  fact valueSource "Diese Position ist nach dem Werkvertrag geschuldet" p.contractuallyDue,
  (match p.rendered with
   | .performance event rendered => .all [
     event.seen r.asOf "Unternehmer hat die bezeichnete Leistung erbracht" [valueSource],
     r.onOrAfterConclusion event valueSource,
     fact valueSource "Leistung ist dem Unternehmer und dieser Position zugeordnet" rendered]
   | .material material => material.eligible p.ref r
   | .unknown => gap valueSource "Tatsächliche Erbringung der bezeichneten Position ist geprüft"
   | .disputed => fact valueSource "Tatsächliche Erbringung ist streitig" .disputed),
  fact valueSource "Ermittelter Wert bezieht sich auf den vertraglich geschuldeten und tatsächlich erbrachten Umfang"
    p.valueCorrespondsToThisPosition,
  p.assessedValueCents.checked "Wert der konkreten Werkposition in Cent" [valueSource] (fun _ => .top)]

structure Itemization where
  ref : WorkRef
  id : String
  recipient : String
  received : Observation
  positions : List String
  permitsRapidReview : Evidence := .unknown
  permitsReliableReview : Evidence := .unknown
  deriving Repr

def Itemization.proves (s : Itemization) (p : List Position) (r : Review) : Guard := .all [
  r.inCase s.ref statementSource,
  .check "Diese Aufstellung ist bezeichnet und ging an den Besteller"
    (!s.id.isEmpty && s.recipient == r.ref.customer),
  s.received.seen r.asOf "Aufstellung für die nachgewiesenen Leistungen ist zugegangen" [statementSource],
  r.onOrAfterConclusion s.received statementSource,
  .check "Aufstellung weist jede abgerechnete Leistungsposition einzeln aus"
    (s.positions.Nodup && s.positions.length == p.length && p.all (fun e => s.positions.contains e.ref.id)),
  .all (p.map fun position =>
    match position.renderedAt,s.received.when? with
    | some rendered,some received => .check s!"Bei Zugang der Aufstellung ist die Position {position.ref.id} bereits erbracht oder bereitgestellt"
      (rendered.noLaterThan received)
    | _,_ => gap statementSource s!"Zeitpunkt der Erbringung oder Bereitstellung der Position {position.ref.id} ist dem Aufstellungszugang zugeordnet"),
  fact statementSource "Aufstellung ermöglicht eine rasche Beurteilung der Leistungen" s.permitsRapidReview,
  fact statementSource "Aufstellung ermöglicht eine sichere Beurteilung der Leistungen" s.permitsReliableReview]

inductive AcceptanceReview where
  | occurred (ref : WorkRef) (event : Observation) (legallyEffective : Evidence)
  | notYet (establishedForThisAssessment : Evidence)
  | unknown | disputed
  deriving Repr

def AcceptanceReview.notAccepted (a : AcceptanceReview) (r : Review) : Guard :=
  match a with
  | .notYet established => fact burdenSource "Die Leistung ist im geprüften Zeitpunkt noch nicht abgenommen" established
  | .occurred ref event legallyEffective =>
    if ref != r.ref then gap burdenSource "Abnahmebefund ist diesem Werk zugeordnet"
    else match event.when? with
    | some t =>
      if t.noLaterThan r.asOf && (r.onOrAfterConclusion event burdenSource).established then
        .deny (fact burdenSource "Das bezeichnete Werk ist bereits wirksam abgenommen" legallyEffective)
      else gap burdenSource "Rechtlich wirksame Abnahme ist dem geprüften Vertragszeitraum zugeordnet"
    | none => gap burdenSource "Zeitpunkt der Abnahme desselben Werkes ist geprüft"
  | .unknown => gap burdenSource "Abnahme im Zeitpunkt der Beweislastprüfung ist festgestellt"
  | .disputed => fact burdenSource "Abnahme im Zeitpunkt der Beweislastprüfung ist streitig" .disputed

structure ProgressRequest where
  ref : WorkRef
  id : String
  positions : List Position
  statement : Itemization
  acceptance : AcceptanceReview := .unknown
  deriving Repr

def ProgressRequest.supported (p : ProgressRequest) (r : Review) : Guard := .all [
  r.inCase p.ref valueSource,
  .check "Der konkrete Abschlag umfasst verschiedene bestimmte Leistungspositionen"
    (!p.id.isEmpty && !p.positions.isEmpty && (p.positions.map (·.ref.id)).Nodup),
  .all (p.positions.map (·.eligible r)),p.statement.proves p.positions r]

def ProgressRequest.conformityBurdenOnContractor (p : ProgressRequest) (r : Review) : Guard := .all [
  r.inCase p.ref burdenSource,p.acceptance.notAccepted r]

def ProgressRequest.cents (p : ProgressRequest) (r : Review) : Option Nat :=
  if (p.supported r).established then
    p.positions.foldlM (fun total position => position.assessedValueCents.value?.map (total + ·)) 0
  else none

inductive WithholdingBasis where
  | regular (necessaryCureCents : Nat) (doubleAppliesHere : Evidence)
  | special (appropriateCents : Nat) (amountLegallyAppropriateHere : Evidence)
  | unknown | disputed
  deriving Repr

structure Withholding where
  ref : WorkRef
  request : String
  affectedPosition : ComponentRef
  basedOnSpecificNonconformity : Evidence := .unknown
  basis : WithholdingBasis
  deriving Repr

def Withholding.available (w : Withholding) (p : ProgressRequest) (r : Review) : Guard := .all [
  p.supported r,
  .check "Zurückbehaltung betrifft diese Abschlagsforderung und genau dieses Werk"
    (w.request == p.id && w.ref == p.ref),
  fact withholdingSource "Beanstandung betrifft gerade die bezeichnete Leistung und ihren vertragswidrigen Zustand"
    w.basedOnSpecificNonconformity,
  match p.positions.find? (·.ref == w.affectedPosition) with
  | some e => .deny (fact withholdingSource "Die bereits erbrachte Position ist vertragsgemäß" e.conformsToContract)
  | none => gap withholdingSource "Beanstandete Position gehört zum verlangten Abschlag"]

def Withholding.amount (w : Withholding) (p : ProgressRequest) (r : Review) : Option Nat := do
  if !(w.available p r).established then none
  else
    let total ← p.cents r
    match w.basis with
    | .regular expenses .yes => some (min total (2 * expenses))
    | .special appropriate .yes => some (min total appropriate)
    | _ => none

def Withholding.proportionEstablished (w : Withholding) (p : ProgressRequest) (r : Review) : Guard := .all [
  w.available p r,
  match w.amount p r with
  | some amount => fact proportionSource s!"Der nach dem konkreten Umfang angemessene Teil des Abschlags beträgt {amount} Cent" .yes
  | none => gap proportionSource "Kosten der Mangelbeseitigung oder eine rechtlich beurteilte abweichende Höhe sind bestimmt"]

namespace Examples

open WorkContracts.Examples (ref contract day)

def restoration : ComponentRef := ⟨ref,"Rahmen restauriert"⟩
def component : ComponentRef := ⟨ref,"Besonders angefertigte Saitenhalterung"⟩
def deliveredPerformance : Position := ⟨restoration,.yes,.performance (.occurred (day 2029 4 11)) .yes,.found 85000,.yes,.no⟩
def guarantor : FinancialSecurity := ⟨component,"Bürgschaft G-11",.guarantee,"Kreditbank S",.creditInstitution,ref.customer,
  .occurred (day 2029 4 17),.yes,.yes⟩
def material : Material := ⟨component,.yes,.individuallyMadeAndOffered (.occurred (day 2029 4 16)) .yes .yes,.security,
  .financialSecurity guarantor⟩
def extra : Position := ⟨component,.yes,.material material,.found 31000,.yes,.yes⟩
def statement : Itemization := ⟨ref,"Liste I-77",ref.customer,.occurred (day 2029 5 1),
  [restoration.id,component.id],.yes,.yes⟩
def requested : ProgressRequest := ⟨ref,"Abschlag A-4",[deliveredPerformance,extra],statement,.notYet .yes⟩
def unpaid : Withholding := ⟨ref,requested.id,restoration,.yes,.regular 9000 .yes⟩
def ownedMaterial : Material := {material with
  choice := .ownership
  assurance := .ownershipTransferred (.occurred (day 2029 4 17)) .yes}
def chosenOwnership : Material := {material with choice := .ownership}
def unqualifiedGuarantor : FinancialSecurity := {guarantor with permittedToOperateWithinGermanScope := .no}
def unsecured : Material := {material with assurance := .financialSecurity unqualifiedGuarantor}
def withMaterial (m : Material) : ProgressRequest :=
  {requested with positions := [deliveredPerformance,{extra with rendered := .material m}]}

theorem contractual_rendering_and_suitable_itemization_determine_the_amount :
    requested.cents contract = some 116000 ∧
      ({requested with statement.received := .occurred (day 2029 4 10)}).cents contract = none ∧
      ({requested with statement.received := .occurred (day 2029 4 16)}).cents contract = some 116000 ∧
      ({requested with statement.permitsReliableReview := .no}).cents contract = none ∧
      ({requested with positions := [{deliveredPerformance with contractuallyDue := .no},extra]}).cents contract = none ∧
      ({requested with positions := [deliveredPerformance,deliveredPerformance]}).cents contract = none := by decide

theorem retention_of_appropriate_part_and_proof_burden_before_acceptance :
    (unpaid.available requested contract).established = true ∧ unpaid.amount requested contract = some 18000 ∧
      ({unpaid with basis := .special 5000 .yes}).amount requested contract = some 5000 ∧
      ({unpaid with basis := .regular 200000 .yes}).amount requested contract = some 116000 ∧
      (requested.conformityBurdenOnContractor contract).established = true ∧
      (({requested with acceptance := .occurred ref (.occurred (day 2029 6 1)) .yes}).conformityBurdenOnContractor
        contract).established false = true := by decide

theorem finished_materials_require_the_customers_choice_and_authorized_financial_security :
    (material.eligible component contract).established = true ∧
      (({material with choice := .ownership}).eligible component contract).established false = true ∧
      (ownedMaterial.eligible component contract).established = true ∧
      (({material with status := .individuallyMadeAndOffered (.occurred (day 2029 4 16)) .yes .no}).eligible
        component contract).established false = true ∧
      (({guarantor with permittedToOperateWithinGermanScope := .no}).qualifies component contract).established false = true := by decide

private def render (id description : String) (p : ProgressRequest) (w : Withholding) (m : Material)
    (s : FinancialSecurity) : PackageCase := caseFor id description contract [
  finding contract "progress-for-value" [valueSource] "Abschlag entspricht dem bezifferten erbrachten Vertragswert"
    (p.supported contract),
  finding contract "progress-nonconformity-withholding" [withholdingSource] "Besteller kann einen angemessenen Teil verweigern"
    (w.available p contract),
  finding contract "progress-conformity-burden" [burdenSource] "Beweislast für vertragsgemäße Leistung liegt beim Unternehmer"
    (p.conformityBurdenOnContractor contract),
  finding contract "progress-appropriate-portion" [proportionSource] "Angemessener Teil des Abschlags ist bemessen"
    (w.proportionEstablished p contract),
  finding contract "progress-itemization" [statementSource] "Die Aufstellung ermöglicht rasche und sichere Beurteilung"
    (p.statement.proves p.positions contract),
  finding contract "progress-materials" [materialsSource] "Die konkrete Materialposition kann in den Abschlag eingehen"
    (m.eligible component contract),
  finding contract "progress-payment-promise" [paymentPromiseSource] "Die Garantie erfüllt die Voraussetzungen des Zahlungsversprechens"
    (s.qualifies component contract)]

def cases : List PackageCase := [
  render "WP-ABSCHLAG" "Erbrachte Arbeit, bereitgestelltes Bauteil und geschuldeter Einbehalt" requested unpaid material guarantor,
  render "WP-LISTE-MANGELHAFT" "Aufstellung erlaubt keine sichere Überprüfung"
    {requested with statement.permitsReliableReview := .no} unpaid material guarantor,
  render "WP-LISTE-VOR-LEISTUNG" "Die Vorabaufstellung weist die erst später erbrachten Leistungen nicht nach"
    {requested with statement.received := .occurred (day 2029 4 10)} unpaid material guarantor,
  render "WP-BESTELLERWAHL" "Besteller wählt Eigentum, aber Unternehmer legt nur eine Garantie vor"
    (withMaterial chosenOwnership) unpaid chosenOwnership guarantor,
  render "WP-GARANTIE-NICHT-BEFUGT" "Aussteller ist zum Geschäftsbetrieb im Geltungsbereich nicht befugt"
    (withMaterial unsecured) unpaid unsecured unqualifiedGuarantor,
  render "WP-ABNAHME" "Werk ist bei der Prüfung bereits abgenommen"
    {requested with acceptance := .occurred ref (.occurred (day 2029 6 1)) .yes} unpaid material guarantor]

end Examples

def package : Package := ⟨"work-progress-payments","Abschlagszahlungen nach § 632a BGB",Examples.cases⟩

end GermanLegalLean.BGB.WorkProgressPayments
