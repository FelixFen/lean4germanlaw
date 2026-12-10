import GermanLegalLean.Statutes.BGB.PartnershipDissolutionGrounds

namespace GermanLegalLean.Verification.IndependentPartnershipDissolution

open GermanLegalLean.BGB

open PartnershipFormationAndSeat PartnershipDissolutionGrounds
open PerformanceBreach (Occurrence)
open Obligations (Datum)

private def corporation := "Komet Vermögensgesellschaft GmbH K34"
private def anotherCorp := "Treuhand Anlageverwaltung AG L24"
private def identifier : Ref := ⟨"Rechtsfähige Planungsgemeinschaft GbR Z15","Gesellschaftsvertrag vom Vertragsakt F18"⟩
private def foundation : Formation := ⟨identifier,⟨"Vertragsabschluss F18",200,.yes⟩,[corporation,anotherCorp],
  "Gemeinsame Herstellung der Flutschutzanlage G9",500,.yes,.yes,.yes⟩
private def entity : Company := ⟨foundation,.found (some ⟨identifier,foundation.founded,.yes,.unknown,.yes,.no,.unknown⟩),.unknown⟩
private def event (id : String) (t : Tick) : CompanyEvent := ⟨identifier,⟨id,t,.yes⟩,.unknown⟩
private def missing (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.premises.any (·.evidence == Evidence.disputed)
private def primaryCorp : Member := ⟨corporation,.legalEntity,.yes,.yes⟩
private def corps : List Member := [primaryCorp,⟨anotherCorp,.legalEntity,.yes,.yes⟩]
private def roster (asOf : Tick) : Roster := ⟨identifier,asOf,corps,.yes⟩
private def enough (asOf : Tick) : PartnerStructure := ⟨roster asOf,[]⟩

private def term : Expiration := ⟨event "Ablauf der tatsächlich gerade noch geltenden Vertragsfrist" 423,"Befristungsklausel D1",.yes⟩
private def opening : Opening := ⟨event "Tatsächliche Insolvenzeröffnung" 435,"Insolvenzgericht G38","Eröffnungsakte F1",identifier,.yes⟩
private def termination : Termination :=
  ⟨event "Zeitpunkt wirksamer Kündigung" 433,"Erklärung E1",corporation,.entireCompany,.yes⟩
private def declared : Resolution := ⟨event "Zeitpunkt wirksamen Auflösungsbeschlusses" 437,"Beschluss R14",.yes⟩
private def completedGoal : PurposeState := ⟨event "Tatsächlich fertig ausgestalteter gemeinsamer Zweck" 442,foundation.purpose,.yes,.yes,.no⟩
private def achievedAt : GroundEvidence := .purposeAchieved completedGoal
private def missedGoal : PurposeState := ⟨event "Eingetretene Unmöglichkeit gerade des Hauptzwecks" 441,foundation.purpose,.yes,.no,.yes⟩
private def impossibleAt : GroundEvidence := .purposeImpossible missedGoal
private def agreed : AdditionalGround := ⟨event "Tatsächliche Partnerinsolvenz" 465,"Individuelle Auflösungsklausel F6",
  .memberInsolvency anotherCorp .yes,.yes,.yes⟩
private def refusal : InsufficientAssets := ⟨event "Tatsächlich erlassener Abweisungsbeschluss B33" 410,"Beschluss B33",
  "Insolvenzaktenzeichen G68","Gericht G38",identifier,event "Tatsächlich wirksame Rechtskraftmarke" 450,.yes,.yes,.yes,.unknown,.yes⟩
private def registry : Registration := ⟨identifier,.society,"Registergericht H4","Registernummer R13",⟨"Tatsächlich vollzogene Eintragung",250,.yes⟩,
  .yes,.unknown,.unknown,.unknown,.unknown⟩
private def moneyCase : AssetlessRecord := ⟨identifier,475,.yes,[⟨corporation,.yes⟩,⟨anotherCorp,.yes⟩]⟩
private def deletion : Deletion := ⟨event "Tatsächlich vollzogene Löschung derselben GbR" 475,registry,registry.court,"Beschluss Z35",.yes,.yes,.unknown,.found moneyCase⟩

theorem ordinary_dissolution_requires_the_bound_operative_event_and_the_concrete_ground :
    (term.effective entity).established ∧
    ({term with currentlyApplicableAgreedTermEndsWithThisEvent := .no}.effective entity).established false ∧
    ({term with endOfTerm := event "Noch künftiges Ende" 510}.effective entity).established false ∧
    (opening.effective entity).established ∧
    ({opening with debtor.company := anotherCorp}.effective entity).established false ∧
    (termination.effective entity).established ∧
    ({termination with target := .membership}.effective entity).established false ∧
    missing ({termination with declarationLegallyOperativeForThisCompany := .unknown}.effective entity) ∧
    (declared.effective entity).established ∧
    ({declared with adoptedResolutionSpecificallyDissolvesThisCompany := .no}.effective entity).established false ∧
    (achievedAt.evaluate entity).time = some 442 ∧ (impossibleAt.evaluate entity).time = some 441 ∧
    disputed ({completedGoal with impossible := .yes}.check entity true) ∧
    (agreed.effective entity).established ∧
    ({agreed with legallyAgreedDissolutionForThisEvent := .no}.effective entity).established false := by decide

private def naturel := "Tatsächlich persönlich haftende natürliche Person N48"
private def natural : Member := ⟨naturel,.naturalPerson,.yes,.yes⟩
private def excludedByDirect : PartnerStructure := ⟨{roster 450 with members := [primaryCorp,natural], listCompleteAtReference := .unknown},[]⟩
private def innerRef : Ref := ⟨"Eingetragene rechtsfähige Partnergesellschaft Z481","Gesellschaftsvertrag I49"⟩
private def licensedInner : Member := ⟨innerRef.company,.capablePartnership innerRef,.yes,.yes⟩
private def innerRoster : Roster := ⟨innerRef,450,[natural,⟨anotherCorp,.legalEntity,.yes,.yes⟩],.yes⟩
private def intermediaryException : PartnerStructure := ⟨{roster 450 with members := [primaryCorp,licensedInner]},[innerRoster]⟩
private def entryWrongCourt := {deletion with deletingCourt := "Fremdes Registergericht"}

theorem finality_and_registry_scope_depend_on_the_exact_company_partners_and_asset_review :
    (refusal.dissolves (enough 450) entity).established ∧
    (refusal.dissolves (enough 450) {entity with formation.asOf := 445}).established false ∧
    ({refusal with refusalWasSpecificallyForCostsNotCovered := .no}.dissolves (enough 450) entity).established false ∧
    disputed ({refusal with finality := event "Andere Datierung der Rechtskraft" 405}.dissolves (enough 405) entity) ∧
    (refusal.dissolves excludedByDirect entity).established false ∧
    (refusal.dissolves intermediaryException entity).established false ∧
    ((GroundEvidence.finalRefusal refusal intermediaryException).exception entity).established ∧
    missing (refusal.dissolves {intermediaryException with partnerRosters := []} entity) ∧
    (deletion.dissolves (enough 475) entity).established ∧
    (entryWrongCourt.dissolves (enough 475) entity).established false ∧
    ({deletion with assets := .found {moneyCase with actuallyLacksAssetsUnderRegisterTest := .no}}.assetPrerequisites (enough 475) entity).established false := by decide

private def unidentifiedNatural := {natural with name := ""}
private def missingIdentity : PartnerStructure := ⟨{roster 450 with members := [primaryCorp,unidentifiedNatural]},[]⟩
private def wrongInnerRefAsMember := {licensedInner with name := "Andere Teilhaberin als in der Rechtsformakte"}
private def illMatchedIntermediate : PartnerStructure := ⟨{roster 450 with members := [primaryCorp,wrongInnerRefAsMember]},[innerRoster]⟩

theorem the_special_routes_do_not_infer_absence_from_missing_or_wrongly_bound_identities :
    (missingIdentity.outer.associated identifier 450 refusalSource).established ∧
    missing (missingIdentity.namedNatural identifier 450 refusalSource) ∧
    missing (refusal.dissolves missingIdentity entity) ∧
    missing (illMatchedIntermediate.protectedIntermediate identifier 450) ∧
    missing (refusal.dissolves illMatchedIntermediate entity) ∧
    (refusal.dissolves {missingIdentity with outer.members := [unidentifiedNatural,natural]} entity).established false ∧
    missing (refusal.dissolves {intermediaryException with partnerRosters := [{innerRoster with reference := 449}]} entity) := by decide

private def unresolvedRefusalBasis := {refusal with noAdvanceOrStundungLegallyPreventedRefusal := .unknown}
private def rejectedRefusalBasis := {refusal with noAdvanceOrStundungLegallyPreventedRefusal := .no}
private def missingDeletionBasis := {deletion with assets := .unknown}
private def rejectedDeletionBasis := {deletion with assets := .found {moneyCase with actuallyLacksAssetsUnderRegisterTest := .no}}

theorem effective_court_decisions_are_evaluated_independently_of_their_original_eligibility :
    (refusal.refusalPrerequisites entity).established ∧
    missing (unresolvedRefusalBasis.refusalPrerequisites entity) ∧
    (unresolvedRefusalBasis.dissolves (enough 450) entity).established ∧
    (rejectedRefusalBasis.refusalPrerequisites entity).established false ∧
    (rejectedRefusalBasis.dissolves (enough 450) entity).established ∧
    (deletion.assetPrerequisites (enough 475) entity).established ∧
    missing (missingDeletionBasis.assetPrerequisites (enough 475) entity) ∧
    (missingDeletionBasis.dissolves (enough 475) entity).established ∧
    (rejectedDeletionBasis.assetPrerequisites (enough 475) entity).established false ∧
    (rejectedDeletionBasis.dissolves (enough 475) entity).established ∧
    ({deletion with effectiveDeletionForLackOfAssets := .no}.dissolves (enough 475) entity).established false := by decide

#print axioms effective_court_decisions_are_evaluated_independently_of_their_original_eligibility
#print axioms ordinary_dissolution_requires_the_bound_operative_event_and_the_concrete_ground
#print axioms finality_and_registry_scope_depend_on_the_exact_company_partners_and_asset_review
#print axioms the_special_routes_do_not_infer_absence_from_missing_or_wrongly_bound_identities

end GermanLegalLean.Verification.IndependentPartnershipDissolution
