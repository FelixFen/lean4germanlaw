import GermanLegalLean.Statutes.BGB.OtherCuratorshipGrounds

namespace GermanLegalLean.Verification.IndependentOtherCuratorshipGrounds

open GermanLegalLean.BGB

open OtherCuratorshipGrounds
open PerformanceBreach (Occurrence)

def event (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
def isOpen (g : Guard) : Bool := !g.established && !g.established false

def file (label object : String) (scope : Scope) : OtherCuratorshipGrounds.Context :=
  ⟨⟨label,object⟩,scope,550,.yes⟩

def atReview (c : OtherCuratorshipGrounds.Context) : SubjectReview := ⟨c.key,c.scope,c.assessedAt⟩
def need (c : OtherCuratorshipGrounds.Context) : Need := ⟨atReview c,.yes⟩

def participantFile := file "Einzelfall W39" "Beteiligtenposition W39" (.individualAffair "Konkrete Auszahlung aus Sicherungsabrede")

def uncertain : UnknownParticipant :=
  ⟨need participantFile,.confirmedUncertain "Zwei objektiv noch in Betracht kommende Zessionare" .yes⟩

theorem disputed_identity_is_distinct_from_unrecorded_information_or_a_known_party :
    (GroundEvidence.participant uncertain |>.evaluate participantFile).measure = .discretionary ∧
      (uncertain.eligible participantFile).established = true ∧
      ({uncertain with status := .established "Identifizierte Zessionarin mit unbekanntem Aufenthaltsort" .yes}.eligible participantFile).established false = true ∧
      isOpen ({uncertain with status := .unresolved}.eligible participantFile) = true ∧
      ({uncertain with need.necessaryCareForExactlyThisInterest := .no}.eligible participantFile).established false = true := by decide +kernel

def succession := file "Nacherbenakte N32" "Konkrete Nacherbenstellung N32" (.individualAffair "Heimfallbedingter Herausgabeanspruch")

def successor : FutureSuccessor :=
  ⟨need succession,"Individuell bestimmter Nachlass N32",succession.key.interest,.notYetConceived .yes,.yes,.yes⟩

theorem both_distinct_future_successor_paths_require_the_uncompleted_succession :
    (successor.eligible succession).established = true ∧
      ({successor with futureIdentity := .namesLater "Erst künftig eintretender Heimfall bestimmt Person" .yes}.eligible succession).established = true ∧
      ({successor with futureIdentity := .alreadyDetermined "Eindeutig bestimmte Nacherbin" .yes}.eligible succession).established false = true ∧
      ({successor with subsequentInheritanceStillPending := .no}.eligible succession).established false = true ∧
      isOpen (successor.eligible {succession with assessedAt := 520}) = true := by decide +kernel

def collected := file "Öffentliche Sammlung S29" "Zeitweiliges Fundraising zur Sicherung einer Ersatzbrücke" (.collectedAssets "Sondervermögen S29")

def oldManager : EntrustedDuty :=
  ⟨atReview collected,"Gebunden berufenes Quartierskomitee","Wirksame gemeinsame Satzungsberufung S29",
    event "Tatsächliche Berufung" 160,.both,.yes,
    .relinquished (event "Vollständiger Wegfall der betreffenden Treuhandfunktion" 310) .yes .unknown⟩

def newManager : EntrustedDuty :=
  ⟨atReview collected,"Nachbesetzte Einrichtung","Nachbesetzung S29",event "Wirksame spätere Nachbesetzung" 420,
    .both,.yes,.continues .yes⟩

def campaign : PublicCampaign :=
  ⟨atReview collected,"Öffentlicher Aufruf für die Ersatzbrücke","Sondervermögen S29","Nutzung der befristeten Ersatzbrücke",
    event "Tatsächlich gesammelte Mittel" 190,.yes,.yes,.yes,[oldManager],.yes⟩

theorem the_named_public_fund_needs_the_confirmed_loss_not_merely_a_partial_personnel_file :
    (campaign.eligible collected).established = true ∧
      ({campaign with actuallyPublicCollection := .no}.eligible collected).established false = true ∧
      ({campaign with delegations := [oldManager,newManager]}.eligible collected).established false = true ∧
      isOpen ({campaign with completeLegallyRelevantRegisterOfEarlierAndCurrentAssignments := .unknown}.eligible collected) = true ∧
      ({campaign with collected.name := oldManager.charged.name}.eligible collected).gaps.any
        (·.evidence == Evidence.disputed) = true := by decide +kernel

def absenteeFile := file "Pflegschaft Personal P41" "Identifizierte Eigentümerin Maja" (.propertyAffair "Maja" "Fällige Depotangelegenheit")

def abroad : AbsentPerson := ⟨need absenteeFile,"Maja",.found 18,.yes,.yes,.known "Sicher bekannter Aufenthalt Hafen" .yes .yes .yes⟩

def noLocation : AbsentPerson :=
  {abroad with whereabouts := .confirmedUnknown "Abgeglichene Aufenthaltsakte P41" .yes}

def mandate : PriorSafeguard :=
  ⟨atReview absenteeFile,"Maja","Geprüfter Geschäftsbesorger","Bezeichnete Vollmacht Depot P41",.powerOfAttorney,
    event "Erteilung der Vollmacht in dieser Angelegenheit" 90,event "Späterer Wegfall der Eignung des Bevollmächtigten" 320,
    .yes,.yes,.unknown⟩

theorem absence_of_an_adult_and_the_two_distinct_location_routes_are_bound_to_this_person :
    (abroad.qualifies absenteeFile .cannotReturnAndManage).established = true ∧
      (abroad.qualifies absenteeFile .unknownWhereabouts).established false = true ∧
      (noLocation.qualifies absenteeFile .unknownWhereabouts).established = true ∧
      ({abroad with completedYears := .found 17}.qualifies absenteeFile .cannotReturnAndManage).established false = true ∧
      ({abroad with whereabouts := .known "Hafen" .yes .yes .no}.qualifies absenteeFile .cannotReturnAndManage).established false = true ∧
      isOpen ({abroad with whereabouts := .known "Hafen" .yes .yes .unknown}.qualifies absenteeFile .cannotReturnAndManage) = true := by decide +kernel

theorem the_genuine_revocation_ground_is_distinct_from_the_actual_revocation :
    ((GroundEvidence.precaution abroad .cannotReturnAndManage mandate).evaluate absenteeFile).supports = true ∧
      ((GroundEvidence.precaution noLocation .unknownWhereabouts mandate).evaluate absenteeFile).supports = true ∧
      ({mandate with fromAbsentee := "Andere Person"}.revocationGround absenteeFile abroad).established false = true ∧
      ({mandate with change.atTime := 83}.revocationGround absenteeFile abroad).established false = true ∧
      ({mandate with change.name := mandate.granted.name}.revocationGround absenteeFile abroad).gaps.any
        (·.evidence == Evidence.disputed) = true := by decide +kernel

#print axioms disputed_identity_is_distinct_from_unrecorded_information_or_a_known_party
#print axioms both_distinct_future_successor_paths_require_the_uncompleted_succession
#print axioms the_named_public_fund_needs_the_confirmed_loss_not_merely_a_partial_personnel_file
#print axioms absence_of_an_adult_and_the_two_distinct_location_routes_are_bound_to_this_person
#print axioms the_genuine_revocation_ground_is_distinct_from_the_actual_revocation

end GermanLegalLean.Verification.IndependentOtherCuratorshipGrounds
