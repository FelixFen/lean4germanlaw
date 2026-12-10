import GermanLegalLean.Statutes.HGB.HeirBusinessLiability
import GermanLegalLean.Statutes.HGB.AcquirerLiabilityOnFirmContinuationCases

namespace GermanLegalLean.HGB.HeirBusinessLiability.Examples

open BGB (PackageCase)
open BGB.AvoidanceGrounds (Moment)
open CompanyRegister (Assessment)

def review : Assessment :=
  ⟨"Erbenhaftung nach Fortführung des Handelsgeschäfts",⟨date("2026-12-10"),0⟩,.yes⟩
def inheritedAt : Moment := ⟨date("2026-03-10"),0⟩
def knowledgeAt : Moment := ⟨date("2026-03-31"),0⟩
def started : Moment := ⟨date("2026-03-20"),0⟩
def ordinaryLast : Moment := ⟨date("2026-06-30"),86399⟩
def ordinaryFirstAfter : Moment := ⟨date("2026-07-01"),0⟩
def afterNormal : Moment := ⟨date("2026-07-10"),0⟩

def take :=
  { AcquirerLiabilityOnFirmContinuation.Examples.takeover with
    assessment := review
    newHolder := "Erbin"
    acquiredInterVivos := .no
    takeoverAt := .occurred inheritedAt }
def debt := AcquirerLiabilityOnFirmContinuation.Examples.debt
def continued : EstateContinuation := ⟨take,.yes,.yes,.heirPersonally,.occurred started⟩
def byAuthorisedCoheir : EstateContinuation := { continued with operator := .authorisedOperator .yes .yes }
def otherHeirOnOwnAccount : EstateContinuation := { continued with operator := .authorisedOperator .no .no }
def noInheritance : EstateContinuation := { continued with acquiredAsHeir := .no }
def otherEstate : EstateContinuation := { continued with estateIncludesBusiness := .no }
def changedName : EstateContinuation :=
  { continued with takeover := { take with nameAfterTakeover := "Nordlicht e.K.", publicContinuityOfFirm := .no } }
def newDebts := { debt with arose := .occurred started }
def keptOperating : CessationWindow :=
  ⟨.occurred knowledgeAt,.absent,.yes,.no,.ordinary,.noLongerAvailableAtDeadline⟩
def timelyClosed : CessationWindow :=
  { keptOperating with stoppedAt := .occurred ordinaryLast, continuedInOtherCapacity := .no, permanentCessation := .yes }
def atBoundary : CessationWindow := { timelyClosed with stoppedAt := .occurred ordinaryFirstAfter }
def lateClosed : CessationWindow := { timelyClosed with stoppedAt := .occurred afterNormal }
def temporarilyClosed : CessationWindow := { timelyClosed with permanentCessation := .no }
def continuesDifferently : CessationWindow := { timelyClosed with continuedInOtherCapacity := .yes }
def knowledgeOpen : CessationWindow := { timelyClosed with knowledgeOfDevolution := .unknown }
def allegedKnowledgeBeforeDeath : CessationWindow := { timelyClosed with knowledgeOfDevolution := .occurred ⟨date("2026-03-01"),0⟩ }
def unresolvedDisclaimer : CessationWindow := { lateClosed with disclaimer := .unresolved }
def timelyDespiteUnresolvedDisclaimer : CessationWindow := { timelyClosed with disclaimer := .unresolved }
def lastForDisclaimer : CessationWindow :=
  { lateClosed with
    stoppedAt := .occurred ⟨date("2026-09-30"),86399⟩
    disclaimer := .openAtDeadline date("2026-09-30") .yes }
def afterDisclaimer : CessationWindow := { lastForDisclaimer with stoppedAt := .occurred ⟨date("2026-10-01"),0⟩ }
def openFloor : CessationWindow :=
  { lateClosed with disclaimer := .openAtDeadline date("2026-09-30") .unknown }
def withoutRepresentative : CessationWindow :=
  { lateClosed with capacity := .assess .limited .yes .no .absentThroughAssessment (.known date("2026-06-15")) }
def withProceduralCapacity : CessationWindow :=
  { lateClosed with capacity := .assess .limited .yes .yes .absentThroughAssessment (.known date("2026-06-15")) }
def capacityUnclear : CessationWindow := { lateClosed with capacity := .unresolved }

def exclusionId := "Haftungsbeschränkung der Erbin"
def message : AcquirerLiabilityOnFirmContinuation.PartyNotification :=
  ⟨exclusionId,take.newHolder,debt.counterparty,.occurred started,.yes,.yes⟩
def declared : HeirExclusion :=
  ⟨exclusionId,take.business,take.newHolder,.yes,.yes,.unilateralDeclarationPermitted,none,some message⟩
def otherCreditor : HeirExclusion := { declared with notice := some { message with recipient := "Andere Person" } }
def needsAuthority : HeirExclusion := { declared with view := .authorityFromDeceasedRequired .no }
def contestedView : HeirExclusion := { declared with view := .unresolved }
def special : AcquirerLiabilityOnFirmContinuation.SpecialUndertaking :=
  .announcedAssumption take.newHolder debt.id .yes (.occurred started)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem section_twenty_seven_requires_actual_continuation_of_the_estate_business_for_that_heir :
    (basicDebtLiability continued debt).established ∧ (basicDebtLiability byAuthorisedCoheir debt).established ∧
    (basicDebtLiability otherHeirOnOwnAccount debt).established false ∧
    (basicDebtLiability noInheritance debt).established false ∧ (basicDebtLiability otherEstate debt).established false ∧
    (basicDebtLiability changedName debt).established false ∧ (basicDebtLiability continued newDebts).established false ∧
    (liableOnSpecialGround changedName debt special).established ∧
    (liableUnrestricted continued debt keptOperating none .yes).established ∧
    (liableUnrestricted continued debt keptOperating (some declared) .yes).established false ∧
    (liableUnrestricted continued debt keptOperating (some otherCreditor) .yes).established ∧
    (liableUnrestricted continued debt keptOperating (some needsAuthority) .yes).established ∧
    !((liableUnrestricted continued debt keptOperating (some contestedView) .yes).established ||
      (liableUnrestricted continued debt keptOperating (some contestedView) .yes).established false) := by decide

theorem effective_cessation_before_expiry_prevents_the_unrestricted_liability :
    (timelyClosed.timely continued).established ∧ (atBoundary.timely continued).established false ∧
    (temporarilyClosed.timely continued).established false ∧ (continuesDifferently.timely continued).established false ∧
    (liableUnrestricted continued debt timelyClosed none .yes).established false ∧
    (liableUnrestricted continued debt atBoundary none .yes).established ∧
    (timelyDespiteUnresolvedDisclaimer.timely continued).established ∧
    !((knowledgeOpen.timely continued).established || (knowledgeOpen.timely continued).established false) := by decide

theorem lacking_representation_moves_the_end_unless_procedural_capacity_applies :
    (withoutRepresentative.capacityExtends continued).established ∧
    (withoutRepresentative.timely continued).established ∧
    (withProceduralCapacity.capacityExtends continued).established false ∧
    (withProceduralCapacity.timely continued).established false ∧
    !((capacityUnclear.capacityExtends continued).established ||
      (capacityUnclear.capacityExtends continued).established false) := by decide

theorem an_open_disclaimer_period_can_extend_but_does_not_replace_the_cessation_requirement :
    (lastForDisclaimer.disclaimerExtends continued).established ∧ (lastForDisclaimer.timely continued).established ∧
    (afterDisclaimer.timely continued).established false ∧ (lateClosed.disclaimerExtends continued).established false ∧
    !((openFloor.disclaimerExtends continued).established || (openFloor.disclaimerExtends continued).established false) ∧
    !((unresolvedDisclaimer.timely continued).established || (unresolvedDisclaimer.timely continued).established false) := by decide

private def row (id details source finding : String) (guard : Guard) : PackageCase :=
  ⟨"hgb-heir-business-" ++ id,details,
    [review.finding source [source] finding guard],review.asOf.tick?,[],[]⟩

private def liability (id details : String) (guard : Guard) : PackageCase :=
  row id details liabilitySource "Die Fortführung begründet die im Fall geprüfte Erwerberhaftung des Erben" guard

private def cessation (id details : String) (w : CessationWindow) : PackageCase :=
  row id details cessationSource "Die Fortführung wurde vor Ablauf der Einstellungsfrist endgültig beendet" (w.timely continued)

private def capacity (id details : String) (w : CessationWindow) : PackageCase :=
  row id details capacitySource "Der Vertretungsmangel verlängert die Einstellungsfrist" (w.capacityExtends continued)

private def disclaimer (id details : String) (w : CessationWindow) : PackageCase :=
  row id details disclaimerSource "Das fortbestehende Ausschlagungsrecht verlängert die Einstellungsfrist" (w.disclaimerExtends continued)

def cases : List PackageCase := [
  liability "heir-continues-estate-business" "Die Erbin betreibt das zum Nachlass gehörende Handelsgeschäft unter der bisherigen Firma weiter."
    (basicDebtLiability continued debt),
  liability "authorised-coheir" "Ein Miterbe führt das Geschäft mit Vollmacht für die betroffene Erbin fort."
    (basicDebtLiability byAuthorisedCoheir debt),
  liability "coheir-on-own-account" "Der Miterbe führt das Geschäft für sich selbst und ohne Vollmacht der betroffenen Erbin fort."
    (basicDebtLiability otherHeirOnOwnAccount debt),
  liability "unrelated-operator" "Die den Betrieb fortführende Person ist nicht Erbe des Nachlasses."
    (basicDebtLiability noInheritance debt),
  liability "not-in-estate" "Das betreffende Handelsgeschäft gehört nicht zum Nachlass."
    (basicDebtLiability otherEstate debt),
  liability "new-trading-name" "Die Erbin führt das Geschäft unter einem nicht fortgeführten Namen."
    (basicDebtLiability changedName debt),
  liability "new-obligation" "Die geprüfte Schuld ist nach dem Erbanfall entstanden."
    (basicDebtLiability continued newDebts),
  liability "announced-undertaking" "Unter neuer Firma gibt die Erbin die Übernahme dieser Altverbindlichkeit handelsüblich bekannt."
    (liableOnSpecialGround changedName debt special),
  liability "unrestricted-after-deadline" "Der Betrieb wird über die Einstellungsfrist fortgeführt."
    (liableUnrestricted continued debt keptOperating none .yes),
  liability "unilateral-exclusion-opposable" "Nach der die einseitige Erklärung zulassenden Auslegung ging dem Gläubiger der Ausschluss rechtzeitig zu."
    (liableUnrestricted continued debt keptOperating (some declared) .yes),
  liability "wrong-creditor-notified" "Die einseitige Ausschlusserklärung erreicht nur einen anderen Gläubiger."
    (liableUnrestricted continued debt keptOperating (some otherCreditor) .yes),
  liability "testamentary-authority-required" "Nach der vorausgesetzten Auslegung scheitert der Ausschluss mangels Ermächtigung."
    (liableUnrestricted continued debt keptOperating (some needsAuthority) .yes),
  liability "contested-exclusion" "Die Anwendbarkeit eines einseitigen Ausschlusses ist im konkreten Fall streitig."
    (liableUnrestricted continued debt keptOperating (some contestedView) .yes),
  cessation "last-second-of-three-month-term" "Die Erbin stellt den Betrieb am kalendarischen letzten Tag der Dreimonatsfrist ein." timelyClosed,
  cessation "first-second-after-expiry" "Der Verkauf und die Einstellung erfolgen erst an der exklusiven Endgrenze." atBoundary,
  cessation "temporary-interruption" "Der Betrieb pausiert vorläufig, ohne endgültig eingestellt zu sein." temporarilyClosed,
  cessation "operation-continues-other-capacity" "Die Erbin beendet nur ihre nominelle Stellung und führt den Betrieb anderweitig weiter." continuesDifferently,
  cessation "date-of-knowledge-unknown" "Der Zeitpunkt der Kenntnis vom Erbanfall ist offen." knowledgeOpen,
  cessation "before-devolution-cannot-trigger" "Der behauptete Kenntniszeitpunkt liegt vor dem Erbanfall." allegedKnowledgeBeforeDeath,
  cessation "early-closure-with-open-extension" "Die Einstellung liegt vor dem gewöhnlichen Fristende, die mögliche Verlängerung ist offen." timelyDespiteUnresolvedDisclaimer,
  cessation "within-disclaimer-extension" "Die Einstellung liegt am letzten Tag der längeren Ausschlagungsfrist." lastForDisclaimer,
  cessation "disclaimer-boundary-passed" "Die Einstellung erfolgt erst nach dem Ende der längeren Ausschlagungsfrist." afterDisclaimer,
  capacity "missing-representative" "Die beschränkt geschäftsfähige Erbin erhält später eine gesetzliche Vertretung." withoutRepresentative,
  capacity "procedural-capacity" "Die beschränkt geschäftsfähige Person ist insoweit prozessfähig." withProceduralCapacity,
  capacity "capacity-open" "Vertretungs- oder Geschäftsfähigkeitsfragen sind ungeklärt." capacityUnclear,
  disclaimer "longer-disclaimer-period" "Das Ausschlagungsrecht ist bei Ablauf der Dreimonatsfrist noch nicht verloren." lastForDisclaimer,
  disclaimer "already-no-disclaimer-right" "Das Ausschlagungsrecht besteht bei Ablauf der Dreimonatsfrist nicht mehr." lateClosed,
  disclaimer "statutory-end-unproved" "Die zeitliche Grenze der fortbestehenden Ausschlagungsmöglichkeit ist ungeklärt." openFloor
]

end GermanLegalLean.HGB.HeirBusinessLiability.Examples

namespace GermanLegalLean.HGB.HeirBusinessLiability

def package : BGB.Package :=
  ⟨"heir-business-liability","Haftung des Erben bei Fortführung eines Handelsgeschäfts nach § 27 HGB",Examples.cases⟩

end GermanLegalLean.HGB.HeirBusinessLiability
