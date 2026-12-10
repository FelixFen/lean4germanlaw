import GermanLegalLean.Statutes.BGB.ContinuedCommunityJudicial
import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntryCases

namespace GermanLegalLean.BGB.ContinuedCommunityJudicialCases

open FamilySupport ContinuedCommunityEntry ContinuedCommunityRefusal ContinuedCommunityAssets
open ContinuedCommunitySuccession ContinuedCommunityEnding ContinuedCommunityJudicial
open ContinuedCommunityEntryCases (fixture)

private def survivor := fixture.death.survivor
private def common := "Gemeinsames Kind C7"
private def former := fixture.death.former
private def refClock : RefusalClock := ⟨former.agreement.contract.id,survivor,.known 416,.known 420,
  .no,.no,some 420,none,.yes,⟨420,462,.sixWeeks,.yes,.no,none,.unknown⟩⟩
private def caseFile : RefusalReview := ⟨fixture,refClock,.none .yes,.none .yes⟩
private def active : ActiveContinuation := ⟨caseFile,.none .yes,"Fortgesetztes Gesamtgut J8",.yes⟩
private def commonShare : ContinuedInterest := ⟨active.continuedPool,common,"Anteil J6",.atFirstDeath,.yes⟩
private def joinedLater : ContinuedInterest := ⟨active.continuedPool,"Gemeinsame Enkelin S7","Anteil W3",
  .earlierReplacement "Anteil W3" (.known 465) .yes,.yes⟩

private def management : ManagementRiskForClaimant := ⟨active.continuedPool,survivor,common,495,.no,.yes,.yes,.yes⟩
private def maintenance : MaintenanceRiskForClaimant := ⟨survivor,common,"Gesetzlicher Unterhalt M2",495,.yes,.yes,.yes⟩
private def care : CareForSurvivor := ⟨active.continuedPool,survivor,"Betreuerin J4","Betreuungsbeschluss G1",495,.yes,.yes⟩
private def parental : ParentRightsReview := ⟨survivor,common,495,.actualForfeiture "Sorgerechtsakte H8" .yes⟩

private def base : PetitionReview := ⟨active,commonShare,survivor,495,.yes,none,none,none,none⟩
private def abuses : PetitionReview := {base with management := some management}
private def cannotManage : PetitionReview := {base with management := some {management with
  unableToManageThisPool := .yes, misusesManagementOfThisPool := .no}}
private def threatToDifferentChild : PetitionReview := {base with management := some {management with
  affectedChild := "Anderes Kind P2"}}
private def noFutureManagementThreat : PetitionReview := {base with management := some {management with
  rightsOfThisChildMayBeSubstantiallyEndangered := .no}}
private def noCausalManagementThreat : PetitionReview := {base with management := some {management with
  meaningfulConnectionOfDangerToInabilityOrAbuse := .no}}
private def maintenanceBreach : PetitionReview := {base with maintenance := some maintenance}
private def noMaintenanceBreach : PetitionReview := {base with maintenance := some {maintenance with
  survivorHasViolatedThisDuty := .no}}
private def noFutureMaintenanceThreat : PetitionReview := {base with maintenance := some {maintenance with
  seriousDangerToFutureMaintenance := .no}}
private def managementInCare : PetitionReview := {base with care := some care}
private def managementOutsideCare : PetitionReview := {base with care := some {care with
  scopeReallyCoversThisPoolsAdministration := .no}}
private def notParticipant : PetitionReview := {managementInCare with applicant.heldThisShareAtTime := .no}
private def actuallyForfeited : PetitionReview := {base with parental := some parental}
private def wouldForfeit : PetitionReview := {base with parental := some {parental with
  basis := .hypotheticalForfeiture .no .yes}}
private def hadCustodyNoForfeitureFound : PetitionReview := {base with parental := some {parental with
  basis := .hypotheticalForfeiture .yes .yes}}

private def ended : EndContext := ⟨{active with continuedPoolStillExistsAtAssessment := .no},survivor,.known 580,.yes,.unknown⟩
private def applied : ActualPetition :=
  ⟨"Antrag P2",common,survivor,"Zuständiges Familiengericht B7","B7.01",.known 495,.yes,.unknown,.unknown⟩
private def judge : CourtTerminationDecision :=
  ⟨applied.court,applied.docket,"Aufhebungsbeschluss M4",common,applied.application,.known 540,.known 580,
    .yes,.yes,.unknown,.unknown⟩
private def final : JudicialTerminationReview := ⟨ended,abuses,applied,judge⟩
private def notFinal : JudicialTerminationReview := {final with decision.finality := ⟨.no,none⟩}
private def unspecifiedFinality : JudicialTerminationReview := {final with decision.finality := {}}
private def wrongDate : JudicialTerminationReview := {final with formal.effectsAt := .known 540}
private def notSamePetition : JudicialTerminationReview := {final with decision.application := "Anderer Antrag J9"}
private def transferMissing : JudicialTerminationReview := {final with decision.docket := "Anderes Verfahren H3"}
private def transferProved : JudicialTerminationReview := {transferMissing with decision.exactProceduralLinkDespiteTransfer := .yes}
private def applicationAfterOrder : JudicialTerminationReview := {final with filed := {applied with
  filed := .known 545, entitlementFromOtherAssessmentAlsoHeldAtFiling := .yes}}
private def separatelyTimedEntitlementUnclear : JudicialTerminationReview := {final with filed.filed := .known 510}
private def applicationBeforeEntry : JudicialTerminationReview := {final with filed := {applied with
  filed := .known 400, entitlementFromOtherAssessmentAlsoHeldAtFiling := .yes}}
private def applicationAtEntryOrderOpen : JudicialTerminationReview := {applicationBeforeEntry with filed.filed := .known 410}
private def applicationAtEntryAfterDeath : JudicialTerminationReview := {applicationAtEntryOrderOpen with
  filed.applicationFollowsEntryWithinSameTick := .yes}
private def contradictoryPetitionRecord : PetitionReview := {base with
  context := {active with continuedPoolStillExistsAtAssessment := .no}
  assessmentOfRight := fixture.death.assessedAt
  care := some {care with assessedAt := fixture.death.assessedAt}}
private def contradictoryActiveRecord : JudicialTerminationReview := {final with
  formal.c.continuedPoolStillExistsAtAssessment := .yes}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 54000
set_option maxHeartbeats 190000000

theorem inability_or_abuse_can_support_petition_for_the_concretely_threatened_descendant :
    abuses.managementCause.established ∧ abuses.mayApply.established ∧
    cannotManage.managementCause.established ∧ openGuard threatToDifferentChild.managementCause ∧
    noFutureManagementThreat.managementCause.established false ∧ noCausalManagementThreat.managementCause.established false :=
  by decide

theorem future_threat_to_maintenance_does_not_replace_breach :
    maintenanceBreach.maintenanceCause.established ∧ maintenanceBreach.mayApply.established ∧
    noMaintenanceBreach.maintenanceCause.established false ∧ noFutureMaintenanceThreat.maintenanceCause.established false :=
  by decide

theorem a_qualified_applicant_and_management_in_the_assigned_care_scope :
    managementInCare.careCause.established ∧ managementInCare.mayApply.established ∧
    managementOutsideCare.careCause.established false ∧ notParticipant.mayApply.established false :=
  by decide

theorem custody_forfeiture_is_actual_or_hypothetical_only_when_custody_is_not_held :
    actuallyForfeited.parentalCause.established ∧ actuallyForfeited.mayApply.established ∧
    wouldForfeit.parentalCause.established ∧ wouldForfeit.mayApply.established ∧
    hadCustodyNoForfeitureFound.parentalCause.established false :=
  by decide

theorem judicial_termination_requires_finality_and_acts_at_that_date :
    final.ordered.established ∧ final.ends.established ∧
    ((final.rules joinedLater).head?.map (·.eventAt)) = some (some 580) ∧
    notFinal.ordered.established ∧ notFinal.ends.established false ∧ openGuard unspecifiedFinality.ends ∧
    wrongDate.ends.established false ∧ openGuard contradictoryActiveRecord.ends :=
  by decide

theorem verified_order_links_to_this_petition_and_terminates_for_other_participants :
    (final.affects joinedLater).established ∧
    (final.affects {joinedLater with heldThisShareAtTime := .no}).established false ∧
    notSamePetition.ends.established false ∧ openGuard transferMissing.ends ∧ transferProved.ends.established ∧
    applicationAfterOrder.ends.established false ∧ openGuard separatelyTimedEntitlementUnclear.ends ∧
    applicationBeforeEntry.ends.established false ∧ openGuard applicationAtEntryOrderOpen.ends ∧
    applicationAtEntryAfterDeath.ends.established ∧ openGuard contradictoryPetitionRecord.mayApply :=
  by decide

private def demo (id story : String) (branches : List (Branch String)) (atTime : Tick) : PackageCase :=
  ⟨"FGGA-" ++ id,story,branches,some atTime,[],[]⟩

def cases : List PackageCase :=
  let petition (id story : String) (r : PetitionReview) := demo id story r.rules r.assessmentOfRight
  let decision (id story : String) (r : JudicialTerminationReview) :=
    demo id story (r.rules joinedLater) r.formal.c.review.death.assessedAt
  [
    petition "MISSBRAUCH-GEFAEHRDET-BETEILIGTES-KIND" "Der Überlebende missbraucht seine Verwaltung des konkreten Gesamtguts und gefährdet dadurch die künftigen Rechte des Antragstellers erheblich." abuses,
    petition "UNFAEHIGKEIT-GEFAEHRDET-BETEILIGTES-KIND" "Der Überlebende ist für dieses Gesamtgut nachweislich konkret verwaltungsunfähig und gefährdet dadurch die Rechte des Kindes." cannotManage,
    petition "GEFAHR-AKTE-BETRIFFT-ANDERES-KIND" "Belegt ist lediglich die Gefährdung eines anderen Kindes. Die Situation des konkret antragstellenden Kindes ist offen." threatToDifferentChild,
    petition "ERHEBLICHE-FOLGE-FUER-KIND-AUSGESCHLOSSEN" "Verwaltungsmissbrauch steht fest. Eine dadurch drohende erhebliche Gefährdung der künftigen Rechte gerade dieses Kindes ist ausdrücklich ausgeschlossen." noFutureManagementThreat,
    petition "VERLETZTER-UND-KUENFTIG-GEFAEHRDETER-UNTERHALT" "Die gesetzliche Unterhaltspflicht gegenüber dem Kind wurde verletzt. Für denselben Unterhalt besteht nachweislich eine erhebliche Zukunftsgefahr." maintenanceBreach,
    petition "UNTERHALT-KUENFTIG-GEFAEHRDET-ABER-KEINE-VERLETZUNG" "Konkrete Gefahr für den Unterhalt wurde festgestellt. Die zugehörige Pflicht wurde bisher nachweislich eingehalten." noMaintenanceBreach,
    petition "VERWALTUNG-IM-KONKRETEN-BETREUUNGSAUFGABENKREIS" "Die Betreuerin ist für den Überlebenden wirksam bestellt. Ihr rechtlich bestätigter Aufgabenkreis erfasst die Verwaltung gerade dieses Gesamtguts." managementInCare,
    petition "VERWALTUNG-AUSSERHALB-DES-BETREUUNGSAUFGABENKREISES" "Die Betreuung des Überlebenden besteht. Die konkrete Verwaltung gehört ausdrücklich nicht zum Aufgabenkreis." managementOutsideCare,
    petition "ANTRAGSTELLER-HAT-DEN-BEHAUPTETEN-ANTEIL-NICHT" "Betreuung und zugeordnete Verwaltungsaufgabe sind belegt. Der konkret behauptete Anteil des Antragstellers ist ausdrücklich widerlegt." notParticipant,
    petition "SORGE-TATSAECHLICH-VERWIRKT" "Der Überlebende hat für genau diesen antragstellenden Abkömmling die elterliche Sorge nach konkret geprüfter Rechtsgrundlage verwirkt." actuallyForfeited,
    petition "SORGE-HYPOTHETISCH-VERWIRKT" "Dem Überlebenden stand die elterliche Sorge nicht zu. Für die gesetzlich bezeichnete Gegenlage ist die Verwirkung im konkreten Verhältnis festgestellt." wouldForfeit,
    petition "HYPOTHETISCHE-VORAUSSETZUNG-NICHT-ERFUELLT" "Die elterliche Sorge stand dem Überlebenden tatsächlich zu. Belegt ist allein eine hypothetische Beurteilung ohne tatsächliche Verwirkung." hadCustodyNoForfeitureFound,
    decision "BESCHLUSS-RECHTSKRAEFTIG-UND-ALLE-ANTEILE-BETROFFEN" "Ein Kind beantragt an Tag 495 die Aufhebung. Der Beschluss ergeht an Tag 540 und ist ab Tag 580 rechtskräftig. Ein weiteres Kind ist beteiligt und hat keinen Antrag gestellt." final,
    decision "BESCHLUSS-ERLASSEN-RECHTSKRAFT-NOCH-NICHT" "Das zuständige Gericht ordnete die Aufhebung an. Die Rechtskraft ist ausdrücklich noch nicht eingetreten." notFinal,
    decision "BESCHLUSS-RECHTSKRAFT-OFFEN" "Der Beschluss liegt vor. Sein rechtlicher Eintritt der Rechtskraft ist noch nicht festgestellt." unspecifiedFinality,
    decision "ANTRAG-ERST-NACH-BESCHLUSS" "Die dem Beschluss angeblich zugrunde liegende einzige Antragstellung erfolgte fünf Tage nach Beschlusserlass." applicationAfterOrder,
    decision "VERWEISUNG-VERBINDET-ANTRAG-UND-BESCHLUSS" "Antrag und Aufhebungsbeschluss haben unterschiedliche Aktenzeichen. Die Fortsetzung desselben Verfahrens nach wirksamer Verweisung ist konkret belegt." transferProved,
    decision "GERICHTSAKTEN-VERBINDUNG-OFFEN" "Antrag und Aufhebungsbeschluss werden in verschiedenen Akten geführt. Die rechtlich qualifizierte Fortführung des Verfahrens ist offen." transferMissing,
    decision "ANTRAG-VOR-DEM-URSPRUENGLICHEN-TODESFALL" "Die dem Aufhebungsbeschluss zugrunde liegende Antragsstellung soll noch vor dem ursprünglichen Todesfall liegen. Erst durch diesen Todesfall trat die Fortsetzung ein." applicationBeforeEntry,
    decision "ANTRAG-AN-DER-TODESZEIT-REIHENFOLGE-OFFEN" "Der ursprüngliche Todesfall und der Eingang des Aufhebungsantrags liegen in derselben Zeitmarke. Eine rechtlich belegte Reihenfolge fehlt." applicationAtEntryOrderOpen,
    decision "ANTRAG-AN-DER-TODESZEIT-NACH-EINTRITT" "Todesfall und Antragseingang liegen in derselben Zeitmarke. Es ist ausdrücklich festgestellt, dass der Antrag auf den Eintritt der Fortsetzung folgte." applicationAtEntryAfterDeath,
    petition "WIDERSPRUCH-BESTAND-ZUM-ANTRAGSZEITPUNKT" "Zwei Belege geben für denselben Zeitpunkt gegensätzliche Feststellungen über den Fortbestand der Gemeinschaft an." contradictoryPetitionRecord,
    decision "FORTBESTAND-WIDERSPRICHT-NACHGEWIESENER-RECHTSKRAFT" "Die bestätigte Rechtskraft hat das Ende an Tag 580 zur Folge. Ein anderer Beleg behauptet den rechtlichen Fortbestand gerade dieser Gemeinschaft am späteren Bewertungstag." contradictoryActiveRecord]

def package : Package :=
  ⟨"continued-community-judicial","Gerichtliche Aufhebung der fortgesetzten Gütergemeinschaft (§§ 1495–1496 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityJudicialCases
