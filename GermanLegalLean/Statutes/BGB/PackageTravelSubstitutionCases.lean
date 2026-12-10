import GermanLegalLean.Statutes.BGB.PackageTravelSubstitution
import GermanLegalLean.Statutes.BGB.PackageTravelContractCases

namespace GermanLegalLean.BGB.PackageTravelSubstitutionCases

open PackageTravelSubstitution
open PackageTravelContractCases (trip tick event rider standard limits)
open PackageTravelContracts (caseFor finding)
open LinkedOnlineTravel (PackageBasis)
open Obligations (Datum)

def booking : PackageBasis := .ordinary rider standard limits
def schedule : TravelSchedule := ⟨rider.id,.found (tick (8 * 86400 + 100)),.found (tick (86400 + 100)),.yes⟩
def incoming := "Eda"
def notifyAt (atTime : Tick) (madeAt : Tick := tick 220) := LeaseNoticeEvidence.Access.assessed
  ⟨"Erklärung E22",rider.organiser,⟨madeAt,atTime,.yes,.yes⟩,.yes⟩
def declaration : Declaration := ⟨rider.id,trip.traveller,incoming,rider.organiser,event "Erklärung E22" 220,
  some (notifyAt (tick 230)),.paper .yes,.yes,.yes,.yes,.unknown,.unknown,{}⟩
def prematureDeclaration : Declaration := {declaration with
  issued := event "Erklärung E22" 10
  access := some (notifyAt (tick 20) (tick 10))}
def requirements : Requirements := ⟨rider.id,incoming,.yes⟩
def refused : Objection := ⟨rider.id,rider.organiser,trip.traveller,incoming,declaration.issued.name,
  event "Widerspruch W9" 231,.yes⟩
def entry : Entry := ⟨declaration,schedule,requirements,.absentAfterReview .yes,.found (tick 233),.yes⟩
def prematureEntry : Entry := {entry with declaration := prematureDeclaration,relevantAt := .found (tick 23)}
def shortNotice : Declaration := {declaration with access := some (notifyAt (tick (86400 + 101)))}
def noRequirements : Entry := {entry with requirements.meetsContractualRequirements := .no,objections := .recorded refused .yes}
def charges : SubstitutionCost := ⟨rider.id,declaration.issued.name,"Umbuchungsgebühr F3",event "Mehrkosten entstanden" 238,
  .found 2000,.found 1500,.yes,.yes⟩
def proof : CostProof := ⟨rider.id,declaration.issued.name,rider.organiser,trip.traveller,event "Nachweis Mehrkosten B5" 245,
  .found 2000,.yes⟩
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

theorem seven_day_boundary_is_inclusive_and_shorter_notice_can_still_be_reasonable :
    (declaration.alwaysTimely booking schedule trip).established ∧
    ({declaration with access := some (notifyAt (tick (86400 + 100)))}.alwaysTimely booking schedule trip).established ∧
    (shortNotice.alwaysTimely booking schedule trip).established false ∧
    openIssue (shortNotice.timely booking schedule trip) ∧
    ({shortNotice with legallyReasonableIfUnderSevenDays := .yes}.timely booking schedule trip).established ∧
    ({shortNotice with legallyReasonableIfUnderSevenDays := .no}.timely booking schedule trip).established false ∧
    ({declaration with medium := .absent}.timely booking schedule trip).established false :=
  by decide

theorem objection_requires_unmet_requirements_and_is_separate_from_the_act_of_entering :
    (entry.operative booking trip).established ∧
    (noRequirements.requirements.groundForObjection booking declaration trip).established ∧
    (noRequirements.operative booking trip).established false ∧
    ({entry with objections := .recorded refused .yes}.operative booking trip).established ∧
    ({entry with objections := .unknown}.operative booking trip).established ∧
    openIssue ({noRequirements with objections := .unknown}.operative booking trip) ∧
    ({entry with declaration.participantAcceptanceOtherwiseLegallyEffective := .no}.operative booking trip).established false :=
  by decide

theorem substitution_requires_the_rights_and_obligations_of_a_contract_already_in_force :
    (prematureDeclaration.timely booking schedule trip).established false ∧
    (prematureEntry.operative booking trip).established false ∧
    (prematureEntry.jointlyLiableForPrice booking trip).established false ∧
    ({prematureDeclaration with access := some (notifyAt (tick 230) (tick 10))}.timely booking schedule trip).established false ∧
    openIssue ({declaration with
      issued := event "Erklärung E22" 210
      access := some (notifyAt (tick 230) (tick 210))}.timely booking schedule trip) ∧
    ({declaration with
      issued := event "Erklärung E22" 210
      access := some (notifyAt (tick 230) (tick 210))
      issuedAfterConclusionAtEqualMark := .yes}.timely booking schedule trip).established ∧
    (entry.operative booking trip).established := by
  decide

theorem joint_liability_and_the_actual_cost_proof_respect_recoverable_extent :
    (entry.jointlyLiableForPrice booking trip).established ∧
    (charges.attributed entry booking trip).established ∧
    charges.maximumCents entry booking trip = some 1500 ∧
    ({charges with legallyReasonableCents := .found 2300}.maximumCents entry booking trip) = some 2000 ∧
    ({charges with factuallyIncurredByOrganiser := .no}.recoverable entry booking trip).established false ∧
    ({charges with specificallyCausedByEntry := .no}.recoverable entry booking trip).established false ∧
    (CostProof.owed entry booking trip).established ∧
    (proof.provided entry booking trip).established ∧
    openIssue ({proof with statementOfActualCents := .unknown}.provided entry booking trip) :=
  by decide

theorem amount_cannot_exceed_actual_or_reasonable_expense (c : SubstitutionCost) (e : Entry)
    (b : PackageBasis) (t : PackageTravelContracts.Trip) (actual appropriate demanded : Nat)
    (a : c.actualCents = .found actual) (r : c.legallyReasonableCents = .found appropriate)
    (computed : c.maximumCents e b t = some demanded) :
    demanded ≤ actual ∧ demanded ≤ appropriate := by
  unfold SubstitutionCost.maximumCents at computed
  split at computed
  · simp at computed
  · simp [a,r,Datum.value?] at computed
    rw [← computed]
    exact ⟨Nat.min_le_left _ _,Nat.min_le_right _ _⟩

private def deadlineCase (id description : String) (n : Declaration) : PackageCase := caseFor trip id description [
  finding trip "seven-day-guarantee-satisfied" [sevenDaySource]
    "Der Zugang liegt spätestens am bestätigten Siebentage-Stichtag und ist damit stets rechtzeitig."
    (n.alwaysTimely booking schedule trip),
  finding trip "timely-substitution-declaration" [declarationSource,sevenDaySource]
    "Der Reisende hat den Eintritt des Dritten auf dauerhaftem Datenträger mit angemessener Vorlaufzeit erklärt."
    (n.timely booking schedule trip)]

private def entryCase (id description : String) (e : Entry) (c : SubstitutionCost := charges)
    (p : CostProof := proof) : PackageCase := caseFor trip id description [
  finding trip "organiser-may-object" [objectionSource] "Der Dritte erfüllt die nachgewiesenen Reiseerfordernisse nicht."
    (e.requirements.groundForObjection booking e.declaration trip),
  finding trip "substitute-enters-this-contract" [declarationSource,objectionSource]
    "Der Dritte tritt in die Rechte und Pflichten aus demselben Reisevertrag ein."
    (e.operative booking trip),
  finding trip "joint-travel-price-liability" [jointPriceSource]
    "Ursprünglich Reisender und eintretender Dritter haften für den Reisepreis als Gesamtschuldner."
    (e.jointlyLiableForPrice booking trip),
  finding trip "joint-additional-cost-liability" [jointCostsSource]
    "Als Gesamtschuldner haften der ursprüngliche Reisende und der Dritte für die durch den Eintritt verursachten Mehrkosten."
    (c.attributed e booking trip),
  finding trip "reimbursement-limited-to-reasonable-actual-cost" [recoverySource]
    ((c.maximumCents e booking trip).elim
      "Die verlangten Mehrkosten sind nur im angemessenen und tatsächlich entstandenen Umfang erstattungsfähig."
      (fun amount => s!"Für die geprüfte Position können höchstens {amount} Cent erstattet verlangt werden."))
    (c.recoverable e booking trip),
  finding trip "organiser-owes-actual-cost-proof" [proofSource]
    "Der Veranstalter muss dem ursprünglich Reisenden die Höhe der tatsächlich entstandenen Mehrkosten nachweisen."
    (CostProof.owed e booking trip),
  finding trip "actual-cost-proof-given" [proofSource]
    "Der Nachweis zur Höhe der entstandenen Mehrkosten wurde rechtlich zugeordnet erbracht."
    (p.provided e booking trip)]

def cases : List PackageCase := [
  deadlineCase "651e-SIEBEN-TAGE-GENAU" "Die Erklärung auf Papier geht genau am rechtlich bestimmten Siebentage-Stichtag zu."
    {declaration with access := some (notifyAt (tick (86400 + 100)))},
  deadlineCase "651e-KUERZER-ABER-ANGEMESSEN" "Die Erklärung geht später als sieben Tage vor Reisebeginn zu. Die Frist ist als angemessen beurteilt."
    {shortNotice with legallyReasonableIfUnderSevenDays := .yes},
  deadlineCase "651e-ANGEMESSENHEIT-OFFEN" "Der sichere Stichtag ist überschritten. Die angemessene Frist ist nicht rechtlich beurteilt."
    shortNotice,
  deadlineCase "651e-ANGEMESSENE-FRIST-VERNEINT" "Auch die gesonderte Prüfung der angemessenen Frist fällt nach dem sicheren Stichtag negativ aus."
    {shortNotice with legallyReasonableIfUnderSevenDays := .no},
  deadlineCase "651e-KEIN-DAUERHAFTER-DATENTRAEGER" "Für die abgegebene Erklärung fehlt ein dauerhafter Datenträger."
    {declaration with medium := .absent},
  entryCase "651e-EINTRITT-GESAMTSCHULD" "Der Eintritt ist wirksam. 20 Euro tatsächliche Mehrkosten stehen 15 Euro angemessenem Aufwand gegenüber."
    entry,
  entryCase "651e-ERKLAERUNG-VOR-VERTRAGSSCHLUSS" "Erklärung und möglicher Eintritt liegen vor dem gesicherten Abschluss des Reisevertrags."
    prematureEntry,
  entryCase "651e-REISEERFORDERNISSE-FEHLEN" "Die Ersatzperson erfüllt ein vertragliches Erfordernis nicht. Der Veranstalter widerspricht wirksam."
    noRequirements,
  entryCase "651e-WIDERSPRUCH-TROTZ-GEEIGNETER-PERSON" "Der Dritte erfüllt alle vertraglichen Erfordernisse. Der Widerspruch trägt daher nicht nach § 651e Abs. 2."
    {entry with objections := .recorded refused .yes},
  entryCase "651e-WIDERSPRUCH-AKTE-OFFEN" "Die Ersatzperson erfüllt eine Anforderung nicht. Die Widerspruchsakte ist offen."
    {noRequirements with objections := .unknown},
  entryCase "651e-AUFWAND-NICHT-ENTSTANDEN" "Die Abrechnung macht eine Mehrkostenposition geltend, die dem Veranstalter tatsächlich nicht entstanden ist."
    entry {charges with factuallyIncurredByOrganiser := .no},
  entryCase "651e-KOSTENNACHWEIS-OFFEN" "Der Eintritt und tatsächlich entstandene Mehrkosten sind belegt. Die Höhe im mitgeteilten Nachweis bleibt offen."
    entry charges {proof with statementOfActualCents := .unknown}]

def package : Package := ⟨"package-travel-substitution","Eintritt eines anderen Reisenden nach § 651e BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelSubstitutionCases
