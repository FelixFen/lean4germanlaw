import GermanLegalLean.Statutes.BGB.InheritanceWaiverFormation

namespace GermanLegalLean.Verification.IndependentInheritanceWaiverFormation

open GermanLegalLean.BGB

open InheritanceWaiverFormation
open InheritanceContractFormation (CapacityAt)
open PerformanceBreach (Occurrence)

set_option maxRecDepth 22000
set_option maxHeartbeats 85000000

def ev (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
def context : Case := ⟨"Nachlassakte N36","Erbschaft nach Nora","Nora",620,.yes,some (ev "Erbfall X9" 600)⟩
def other := "Lea"
def baseline : Key := ⟨context.id,context.estate,context.testator,other,"Vertrag V31",
  .statutoryInheritance,.conclude,"Vereinbarung V2",132⟩
def capacity (person : String) (t : Tick) (age : Nat) : CapacityAt :=
  ⟨person,t,⟨some age,.no,.no,.no,.no,.no⟩,.yes⟩
def lackOfCapacity (person : String) (t : Tick) : CapacityAt :=
  ⟨person,t,⟨some 48,.yes,.yes,.no,.no,.no⟩,.yes⟩
def leftEvent := "Erklärung persönlich E31"
def rightEvent := "Annahme E32"
def normalized (k : Key := baseline) (testatorAge sideAge : Nat := 48) : Agreement :=
  let left := capacity k.testator 100 testatorAge
  let right := capacity k.counterparty 132 sideAge
  ⟨context,k.counterparty,k.contractId,k.interest,k.kind,ev k.act k.conclusion,
    ⟨⟨k,k.testator,.personal k.testator .yes,ev leftEvent 100,left,.yes,none⟩,left⟩,
    ⟨k,k.counterparty,.personal k.counterparty .yes,ev rightEvent 132,right,.yes,none⟩,.yes,.yes⟩
def formFor (c : Agreement) : NotarialContract :=
  ⟨c.key,"Notarin S6","Niederschrift U59",leftEvent,rightEvent,.yes,.yes,.yes,.yes,.yes,.yes⟩
def reviewed (c : Agreement) (relation : FamilyRelation := .descendant 1 .yes) : Review :=
  ⟨c,.notarial (formFor c),some ⟨c.key,relation⟩⟩
def normal := reviewed (normalized baseline 48 22)
def openGuard (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem scoped_contract_and_two_notarial_declarations_distinguish_full_and_compulsory_waiver :
    let narrower := reviewed (normalized {baseline with interest := .compulsoryShare} 48 22)
    let unbound := {normal with form := .notarial {formFor normal.contract with recordedSecondDeclaration := "Erklärung zum Vertrag Z8"}}
    let aStranger := reviewed normal.contract .outside
    let aSibling := reviewed normal.contract (.collateral 2 .yes)
    let aPartner := reviewed normal.contract (.lifePartner "Eigenständig festgestellte Lebenspartnerschaft LP8" .yes)
    (normal.ordinaryWaiver .statutoryInheritance).established && (narrower.ordinaryWaiver .compulsoryShare).established &&
    (narrower.ordinaryWaiver .statutoryInheritance).established false && (unbound.ordinaryWaiver .statutoryInheritance).established false &&
    (aStranger.ordinaryWaiver .statutoryInheritance).established false && (aSibling.ordinaryWaiver .statutoryInheritance).established &&
    (aPartner.ordinaryWaiver .statutoryInheritance).established := by
  decide +kernel

theorem the_limited_testators_consent_exemption_belongs_to_formation_rather_than_rescission :
    let personal := normalized baseline 17 26
    let rescission := normalized {baseline with kind := .cancel} 17 26
    let refused := {rescission with testator.declaration.consent := some ⟨rescission.key,context.testator,.absentAfterReview⟩}
    let consent : ConsentFor := ⟨rescission.key,context.testator,
      .priorConsent "Gesetzliche Vertreterin Ines" (ev "Nachgewiesene Einwilligung E98" 80) .yes⟩
    let granted := {rescission with testator.declaration.consent := some consent}
    (reviewed personal).satisfiesFormAndPartyRequirements.established &&
    (personal.testator.exemption personal.key context.asOf).established &&
    (reviewed refused).satisfiesFormAndPartyRequirements.established false &&
    (reviewed granted).satisfiesFormAndPartyRequirements.established &&
    !(granted.testator.exemption granted.key context.asOf).established := by
  decide +kernel

theorem incapable_testator_needs_statutory_authority_and_current_capacity :
    let base := normal.contract
    let personal := {base with
      testator.principal := lackOfCapacity context.testator 100
      testator.declaration.capacity := lackOfCapacity context.testator 100}
    let statutory := {personal with
      testator.declaration.appearance := .represented (.statutoryRepresentative "Ruth" "Gesetzliche Vertretungsstellung geprüft" .yes .yes)
      testator.declaration.capacity := capacity "Ruth" 100 31}
    let agent := {statutory with testator.declaration.appearance := .represented (.ordinaryAgent "Ruth" .yes)}
    let unknown := {statutory with testator.declaration.appearance := .represented (.statutoryRepresentative "Ruth" "Gesetzliche Vertretungsstellung geprüft" .yes .unknown)}
    (reviewed personal).satisfiesFormAndPartyRequirements.established false &&
    (reviewed statutory).satisfiesFormAndPartyRequirements.established &&
    (reviewed agent).satisfiesFormAndPartyRequirements.established false &&
    openGuard (reviewed unknown).satisfiesFormAndPartyRequirements := by
  decide +kernel

theorem two_different_confirmed_times_for_declaration_and_contract_id_dispute_formation :
    let r := reviewed (normalized {baseline with act := leftEvent} 48 22)
    r.contract.testator.declaration.event.atTime < r.contract.concluding.atTime &&
    !(r.ordinaryWaiver .statutoryInheritance).established && disputed r.satisfiesFormAndPartyRequirements := by
  decide +kernel

theorem different_confirmed_times_for_prior_consent_and_conclusion_are_disputed :
    let base := normalized baseline 48 16
    let consent : ConsentFor := ⟨base.key,other,.priorConsent "Rechtlich befugte gesetzliche Vertreterin" (ev base.concluding.name 75) .yes⟩
    let r := reviewed {base with counterparty.consent := some consent}
    !(r.ordinaryWaiver .statutoryInheritance).established && disputed r.satisfiesFormAndPartyRequirements := by
  decide +kernel

#print axioms scoped_contract_and_two_notarial_declarations_distinguish_full_and_compulsory_waiver
#print axioms the_limited_testators_consent_exemption_belongs_to_formation_rather_than_rescission
#print axioms incapable_testator_needs_statutory_authority_and_current_capacity
#print axioms two_different_confirmed_times_for_declaration_and_contract_id_dispute_formation
#print axioms different_confirmed_times_for_prior_consent_and_conclusion_are_disputed


def courtRecord : FormRecord :=
  let facts : GermanLegalLean.BGB.Form.Facts := {
    declarations := .bilateral {} {}
    judicialSettlement := .yes
    declarationsInProtocol := .yes
    protocolMeetsZPO := .yes}
  ⟨normal.contract.key,"Vergleichsprotokoll eines konkret bezeichneten Gerichts",leftEvent,rightEvent,facts⟩

def splitRecord : FormRecord :=
  let facts : GermanLegalLean.BGB.Form.Facts := {
    declarations := .bilateral {} {}
    recordedOffer := .yes
    offerRecordedAt := some 100
    recordedAcceptance := .yes
    acceptanceRecordedAt := some 132}
  ⟨normal.contract.key,"Antrag in N35 und Annahme in N39",leftEvent,rightEvent,facts⟩

theorem court_settlement_and_two_corresponding_active_notarial_recordings_are_distinct_form_paths :
    let court := {normal with form := .throughJudicialSettlement courtRecord}
    let split := {normal with form := .separateNotarialRecordings splitRecord}
    let incompleteCourt := {court with form := .throughJudicialSettlement {courtRecord with facts.protocolMeetsZPO := .unknown}}
    let differentClause := {court with form := .throughJudicialSettlement {courtRecord with recordedSecondDeclaration := "Fremde Vereinbarung"}}
    let reversed := {split with form := .separateNotarialRecordings {
      splitRecord with facts.offerRecordedAt := some 132, facts.acceptanceRecordedAt := some 100}}
    (court.ordinaryWaiver .statutoryInheritance).established && (split.ordinaryWaiver .statutoryInheritance).established &&
    openGuard incompleteCourt.formRequirement && differentClause.formRequirement.established false &&
    reversed.formRequirement.established false := by
  decide +kernel

#print axioms court_settlement_and_two_corresponding_active_notarial_recordings_are_distinct_form_paths

end GermanLegalLean.Verification.IndependentInheritanceWaiverFormation
