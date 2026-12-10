import GermanLegalLean.Statutes.BGB.TortBuildingLiability
import GermanLegalLean.Statutes.BGB.TortFoundationsCases

namespace GermanLegalLean.BGB.TortBuildingCases

open TortFoundationsCases (event asOf)
open TortBuildingLiability

private def harmScope : StructureKey := ⟨"Hof Linkstraße", "Flurstück 15", "Lagerhaus West",
  "Rike", "Dachplatte beschädigt Fahrzeug auf Flurstück 15"⟩
private def damage : BuildingDamage :=
  ⟨harmScope,.separation "Dachplatte Nord",.propertyDamage,event "Dachplatte löst sich" 100,
    event "Fahrzeugschaden" 102,.yes,.yes,.no,.yes,.yes⟩
private def position (holder : String) : PremisesPosition := ⟨harmScope,holder,100,.yes⟩
private def land : LandPossessor := ⟨position "Otto",.yes,.no⟩
private def building : BuildingUnderRight := ⟨position "Lara","Erbbaurecht zur Werkhalle",.yes,.yes,.no⟩
private def substitutes (candidates : List BuildingUnderRight) (complete : Evidence := .yes) : SubstituteRecord :=
  .checked harmScope 100 candidates complete
private def successor : SuccessorOpportunity := ⟨harmScope,"Jasmin",event "Zwischenerwerb" 50,60,.yes,.no,.yes⟩
private def prior : FormerPossessor := ⟨harmScope,"Ari",event "Besitzende Ari" 30,.landAsIfOwner .yes,
  .found 100,.unknown,.no,.checked harmScope 100 [] .yes⟩
private def maintenance : BuildingMaintenance :=
  ⟨position "Sibel",.undertakenForThePossessor (.land land) (event "Unterhaltungsvertrag Sibel" 76),.yes,.no⟩
private def maintenanceFromUse : BuildingMaintenance :=
  {maintenance with title := .dutyUnderOwnRightOfUse "Eigene Nutzung der Werkhalle"}

private def unclearCause : BuildingDamage :=
  {damage with defectOfConstructionCausedFailure := .no, deficientMaintenanceCausedFailure := .unknown}

private def incompleteSuccession : LaterPossessor :=
  .checked harmScope 100 [{successor with couldAvertThePreciseDangerWithDueCare := .no}] .unknown

private def isOpen (condition : Guard) : Bool := !condition.established && !condition.established false

theorem land_liability_requires_scoped_ownership_like_possession_and_an_established_damage_cause :
    (land.compensation damage (substitutes []) asOf).established ∧
    ({land with possessedTheParcelAsIfItWereTheirOwn := .no}.compensation damage (substitutes []) asOf).established false ∧
    ({land with dueCareToPreventThisDanger := .yes}.compensation damage (substitutes []) asOf).established false ∧
    isOpen (land.compensation unclearCause (substitutes []) asOf) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem independently_supported_rightful_building_possession_replaces_the_land_position :
    (building.compensation damage asOf).established ∧
    (land.compensation damage (substitutes [building]) asOf).established false ∧
    isOpen (land.compensation damage (substitutes [{building with position.actualControl := .no}] .unknown) asOf) ∧
    isOpen (land.compensation damage (substitutes [building,{building with heldThisBuildingInExerciseOfThisRight := .no}])
      asOf) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem previous_possession_and_intervening_possession_opportunity_are_separate :
    (prior.compensation damage asOf).established ∧
    ({prior with legallyDeterminedAnnualLimit := .found 99}.compensation damage asOf).established false ∧
    ({prior with laterPossessor := .checked harmScope 100 [successor] .unknown}.compensation damage asOf).established false ∧
    isOpen ({prior with laterPossessor := incompleteSuccession}.compensation damage asOf) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem both_maintenance_titles_can_support_a_separate_responsibility :
    (maintenance.compensation damage asOf).established ∧
    (maintenanceFromUse.compensation damage asOf).established ∧
    ({maintenance with dueCareToPreventThisDanger := .yes}.compensation damage asOf).established false ∧
    isOpen ({maintenance with
      title := .undertakenForThePossessor (.land {land with position.scope.parcel := "Anderes Grundstück"})
        (event "Unterhaltungsvertrag Sibel" 76)}.compensation damage asOf) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"tort-building-" ++ id,description,findings,some asOf,[],[]⟩

private def finding (id source person consequence : String) (guard : Guard) : Branch String :=
  ⟨id,[source],person,consequence,guard,some damage.failed.atTime⟩

private def currentFindings (holder : LandPossessor) (record : SubstituteRecord) : List (Branch String) := [
  finding "land-possessor" currentPossessorSource holder.position.holder
    "Der Eigenbesitzer haftet für den konkreten Schaden aus der Ablösung." (holder.compensation damage record asOf),
  finding "owner-like-possession" ownerLikeSource holder.position.holder
    "Der tatsächliche Besitz besteht in der Rolle des Eigenbesitzers." (holder.ownerLike damage),
  finding "care-exclusion" currentCareSource holder.position.holder
    "Die gebotene Sorgfalt zur Abwendung der konkreten Gefahr schließt die Eigenbesitzerhaftung aus."
    (.all [damage.established asOf currentCareSource,holder.ownerLike damage,.deny (record.applies damage),
      .fact "Gebotene Sorgfalt zur konkreten Gefahrenabwehr" holder.dueCareToPreventThisDanger [currentCareSource]])]

private def priorFindings (holder : FormerPossessor) : List (Branch String) := [
  finding "former-possessor" priorPossessorSource holder.former
    "Die frühere Besitzperson haftet für das Ereignis innerhalb der rechtlich bestimmten Jahresfrist."
    (holder.compensation damage asOf),
  finding "previous-possessor-care" priorCareSource holder.former
    "Zuvor gebotene Sorgfalt schließt die Haftung für die konkrete Gefahr aus."
    (.all [holder.withinYear damage asOf,damage.established asOf priorCareSource,
      .fact "Sorgfalt in der eigenen vorausgegangenen Besitzzeit" holder.dueCareDuringPossession [priorCareSource]]),
  finding "later-possessor-care" successorCareSource holder.former
    "Eine konkrete Abwendungsmöglichkeit eines späteren Besitzers schließt die Nachhaftung aus."
    (.all [holder.withinYear damage asOf,damage.established asOf successorCareSource,
      holder.laterPossessor.couldAvert damage holder.former holder.endOfPossession asOf])]

private def workFinding (holder : BuildingUnderRight) : Branch String :=
  finding "rightful-work-possession" substituteSource holder.position.holder
    "Die Werkbesitzerin kraft Rechts haftet an Stelle des Grundstücksbesitzers." (holder.compensation damage asOf)

private def maintenanceFinding (holder : BuildingMaintenance) : Branch String :=
  finding "responsible-for-maintenance" holder.source holder.position.holder
    "Die für das betroffene Werk unterhaltungspflichtige Person haftet." (holder.compensation damage asOf)

def package : Package := ⟨"tort-building-liability","Einsturz, Ablösung, Besitz und Unterhaltung nach §§ 836–838 BGB",[
  row "land-possessor" "Eine fehlerhaft befestigte Lagerhausplatte beschädigt das Fahrzeug. Eigenbesitz und fehlende Gefahrenabwehr sind belegt."
    (currentFindings land (substitutes [])),
  row "caretaking-owner" "Der Eigenbesitzer hat die gebotene Sorgfalt zur Abwendung dieser konkreten Gefahr nachweislich beobachtet."
    (currentFindings {land with dueCareToPreventThisDanger := .yes} (substitutes [])),
  row "tenant" "Der tatsächliche Besitzer hält das Grundstück fremdnützig. Eigenbesitz ist ausdrücklich ausgeschlossen."
    (currentFindings {land with possessedTheParcelAsIfItWereTheirOwn := .no} (substitutes [])),
  row "separate-building-possession" "Lara hält das Bauwerk auf fremdem Boden in Ausübung ihres Erbbaurechts."
    (currentFindings land (substitutes [building]) ++ [workFinding building]),
  row "mere-use" "Lara nutzt das Bauwerk ohne das einschlägige Besitzrecht. Die Suche nach weiteren Besitzpositionen bleibt offen."
    (let user := {building with heldThisBuildingInExerciseOfThisRight := .no}
     currentFindings land (substitutes [user] .unknown) ++ [workFinding user]),
  row "last-day" "Die Ablösung ereignet sich genau am rechtlich bestimmten Ende der Jahresfrist. Andere Entlastungen sind ausgeschlossen."
    (priorFindings prior),
  row "after-year" "Das rechtlich bestimmte Jahresende lag vor der Ablösung."
    (priorFindings {prior with legallyDeterminedAnnualLimit := .found 99}),
  row "care-before-transfer" "Ari hat in der eigenen früheren Besitzzeit die für die konkrete Gefahr gebotene Sorgfalt beobachtet."
    (priorFindings {prior with dueCareDuringPossession := .yes}),
  row "intervening-possessor" "Eine spätere Zwischenbesitzerin hätte die Gefahr vor dem Einsturz durch gebotene Maßnahmen beseitigen können."
    (priorFindings {prior with laterPossessor := .checked harmScope 100 [successor] .unknown}),
  row "contractual-maintenance" "Sibel übernahm vor der Ablösung die Unterhaltung der Werkhalle für den nachgewiesenen Besitzer."
    [maintenanceFinding maintenance],
  row "undertaking-for-other-work" "Der nachgewiesene Unterhaltungsvertrag für denselben Besitzer erfasst ein anderes Werk."
    [maintenanceFinding {maintenance with coversThisWorkAtTheFailureTime := .no}],
  row "use-right-maintenance" "Sibels eigene Nutzungsposition verpflichtet sie zur Unterhaltung der Werkhalle."
    [maintenanceFinding maintenanceFromUse],
  row "maintained" "Die Unterhaltungspflicht folgte aus der konkreten eigenen Nutzungsposition. Die Gefahr wurde mit gebotener Sorgfalt behandelt."
    [maintenanceFinding {maintenanceFromUse with dueCareToPreventThisDanger := .yes}]
]⟩

end GermanLegalLean.BGB.TortBuildingCases
