import GermanLegalLean.Statutes.BGB.PostDivorceGrossHardship

namespace GermanLegalLean.BGB.PostDivorceGrossHardshipCases

open PostDivorceGrossHardship
open PostDivorceCare (ClaimKey Review Child)
open PostDivorceNeed (AmountContext)
open PostDivorceAdjustment (ChildSafeguards)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe T6","Sinem Kurz","Erik Graf"⟩
private def court : DivorceRequirements.Case := ⟨spouses,"Scheidung D87","Familiengericht",100,880,.no,.yes⟩
private def key : ClaimKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Unterhaltsumfang U99"⟩
private def petition : DivorceRequirements.Petition :=
  ⟨spouses,court.proceeding,"Scheidungsantrag P8",spouses.first,.known 250,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Scheidung F71",.known 310,.known 350,.yes,.unknown,.unknown⟩
private def assessed : Review := ⟨key,court,petition,ruling,600,.yes⟩
private def context : AmountContext := ⟨key,600⟩
private def base (label : String) (i : IssueKind) : GroundFinding := ⟨context,label,i,.yes⟩
private def one (f : GroundFinding) : ReviewOfGrossHardship := ⟨context,.yes,[f],.yes⟩
private def short : GroundFinding := base "Beurteilte kurze Ehe" (.shortMarriage ⟨100,350,.yes,.yes⟩)
private def noAdditionalCareAssessment : GroundFinding :=
  base short.name (.shortMarriage ⟨100,350,.unknown,.yes⟩)
private def notShort : GroundFinding := base short.name (.shortMarriage ⟨100,350,.yes,.no⟩)
private def partnership : GroundFinding := base "Verfestigte Lebensgemeinschaft P17" (.partnership ⟨"Etienne Wolf",600,.yes⟩)
private def wrongPartnership : GroundFinding := base partnership.name (.partnership ⟨"Etienne Wolf",621,.yes⟩)
private def crime : Offence :=
  ⟨"Konkret rechtlich gewürdigter Vermögensvorgang E561",key.creditor,key.debtor,.obligor,.felony .yes,.known 400,.yes⟩
private def againstObligor : GroundFinding := base "Rechtskräftig geklärte Tat A42" (.offence crime)
private def againstRelative : GroundFinding := base "Vorgang gegen nahe verwandte Person R14"
  (.offence {crime with
    victim := "Omara Graf"
    victimRelation := .closeRelative .yes
    classification := .misdemeanor .yes .yes .yes})
private def notIntentional : GroundFinding :=
  base "Nicht vorsätzlich begangenes Vergehen F18" (.offence {crime with classification := .misdemeanor .yes .yes .no})
private def mistakenVictim : GroundFinding := base "Fremde betroffene Person E50"
  (.offence {crime with victim := "Stefan Kroll",victimRelation := .obligor})
private def financialAct : CreditorAct := ⟨key.creditor,"Konkret zugeordnete Vermögensdisposition H15",.known 422⟩
private def induced : GroundFinding := base "Herbeigeführte Bedürftigkeit" (.needCreation ⟨financialAct,.yes,.yes⟩)
private def unrelatedNeed : GroundFinding := base induced.name (.needCreation ⟨financialAct,.no,.yes⟩)
private def disregarded : GroundFinding := base "Schwerwiegendes Vermögensinteresse des Verpflichteten"
  (.propertyInterests ⟨financialAct,key.debtor,"Belegte maßgebliche Vermögensposition",.yes,.yes⟩)
private def caredForButUnknown : GroundFinding := base disregarded.name
  (.propertyInterests ⟨financialAct,key.debtor,"Belegte maßgebliche Vermögensposition",.yes,.unknown⟩)
private def pastBreach : EarlierFamilyDutyBreach :=
  ⟨key.creditor,"Längere Verletzung konkreter Beitragsverpflichtung",.known 172,.known 275,.known 290,.yes,.yes,.yes,.yes,.unknown⟩
private def neglected : GroundFinding := base "Frühere Pflicht zum Beitrag zum Familienunterhalt" (.familyContribution pastBreach)
private def sameTick : GroundFinding := base neglected.name (.familyContribution {pastBreach with through := .known 290})
private def laterBreach : GroundFinding := base neglected.name (.familyContribution {pastBreach with through := .known 308})
private def misconduct : GroundFinding := base "Eindeutig zurechenbares schwerwiegendes Fehlverhalten"
  (.misconduct ⟨financialAct,key.debtor,.yes,.yes⟩)
private def notAttributable : GroundFinding := base misconduct.name (.misconduct ⟨financialAct,key.debtor,.yes,.no⟩)
private def equivalent : GroundFinding := base "Eigenständiger sachbezogen vergleichbarer Grund A5"
  (.comparable ⟨"Anderer rechtlich geprüfter wirtschaftlicher Sachverhalt",.known 480,.propertyInterests,.yes⟩)
private def insufficientWeight : GroundFinding := base equivalent.name
  (.comparable ⟨"Anderer rechtlich geprüfter wirtschaftlicher Sachverhalt",.known 480,.propertyInterests,.no⟩)
private def contradictory : ReviewOfGrossHardship := ⟨context,.yes,[short,notShort],.yes⟩
private def independentCause : ReviewOfGrossHardship := {contradictory with issues := contradictory.issues ++ [partnership]}
private def child : Child := ⟨key,"Gemeinschaftliches Kind für maßgebliche Kindesbelange",.known 230,.yes⟩
private def protectedChild : ChildSafeguards := ⟨context,[⟨child,600,.yes,.yes⟩],.yes⟩
private def denyClaim : RemedyAssessment := ⟨context,.deny,protectedChild,.yes,.yes⟩
private def lowerAmount : RemedyAssessment :=
  ⟨context,.reduce (some ⟨context,87500,62500,.yes⟩),protectedChild,.yes,.yes⟩
private def lapse : RemedyAssessment := ⟨context,.limitDuration (some 580) .yes,protectedChild,.yes,.yes⟩
private def notYetLapsed : RemedyAssessment := {lapse with measure := .limitDuration (some 630) .yes}
private def onlyConsidered : RemedyAssessment := {denyClaim with legallySelectedForThisCase := .unknown}
private def endsButChildNeeds : RemedyAssessment := {lapse with children.children := [⟨child,600,.yes,.no⟩]}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 42000
set_option maxHeartbeats 290000000

theorem length_and_partnership_use_distinct_relationship_conditions :
    ((one short).ground assessed).established ∧ openGuard ((one noAdditionalCareAssessment).ground assessed) ∧
    ((one notShort).ground assessed).established false ∧ ((one partnership).ground assessed).established ∧
    openGuard ((one wrongPartnership).ground assessed) ∧
    disputed (contradictory.ground assessed) ∧ (independentCause.ground assessed).established :=
  by decide

theorem qualifying_offence_requires_the_proved_actor_victim_and_kind :
    ((one againstObligor).ground assessed).established ∧ ((one againstRelative).ground assessed).established ∧
    ((one notIntentional).ground assessed).established false ∧ ((one mistakenVictim).ground assessed).established false :=
  by decide

theorem economic_hardship_grounds_require_the_specific_effect_or_relevant_interests :
    ((one induced).ground assessed).established ∧ ((one unrelatedNeed).ground assessed).established false ∧
    ((one disregarded).ground assessed).established ∧ openGuard ((one caredForButUnknown).ground assessed) :=
  by decide

theorem pre_separation_breach_and_equivalent_misconduct_have_independent_evidence :
    ((one neglected).ground assessed).established ∧ openGuard ((one sameTick).ground assessed) ∧
    ((one laterBreach).ground assessed).established false ∧ ((one misconduct).ground assessed).established ∧
    ((one notAttributable).ground assessed).established false ∧ ((one equivalent).ground assessed).established ∧
    ((one insufficientWeight).ground assessed).established false :=
  by decide

theorem only_actually_selected_and_fully_qualified_effects_yield_amounts_or_conflicts :
    (onlyConsidered.justified (one partnership) assessed).established ∧
    openGuard (onlyConsidered.effect (one partnership) assessed) ∧
    denyClaim.currentCents (one partnership) assessed = some 0 ∧
    lowerAmount.currentCents (one partnership) assessed = some 62500 ∧
    (lapse.pastEnd (one partnership) assessed).established ∧
    (notYetLapsed.pastEnd (one partnership) assessed).established false ∧
    (endsButChildNeeds.effect (one partnership) assessed).established false ∧
    (currentAmountConflicts [onlyConsidered,lowerAmount,notYetLapsed] (one partnership) assessed).isEmpty ∧
    ((currentAmountConflicts [denyClaim,lowerAmount] (one partnership) assessed).map
      (fun c => (c.firstCents,c.secondCents))) = [(0,62500)] :=
  by decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"HART-" ++ id,story,findings,some 600,[],[]⟩

def cases : List PackageCase := [
  demo "KURZE-EHE-UND-VERFESTIGTE-LEBENSGEMEINSCHAFT" "Kurze Ehedauer wird unter Berücksichtigung der konkret geprüften Betreuungszeit eingeordnet. Eine verfestigte Lebensgemeinschaft muss am Unterhaltszeitpunkt vorliegen. Gegenläufige Belege zum selben Grund bleiben streitig und ein anderer belegter Grund ist eigenständig."
    ([one short,one noAdditionalCareAssessment,one notShort,one partnership,one wrongPartnership,contradictory,independentCause].flatMap (·.rules assessed)),
  demo "VERBRECHEN-ODER-SCHWERES-VORSAETZLICHES-VERGEHEN" "Im synthetischen Beispiel ist ein Verbrechen gegen den Verpflichteten oder ein schweres vorsätzliches Vergehen gegen seine rechtlich nahe verwandte Person gesondert belegt. Eine falsch zugeordnete Opferrolle oder fehlender Vorsatz beim Vergehen trägt den Zweig nicht."
    ([againstObligor,againstRelative,notIntentional,mistakenVictim].flatMap fun item => (one item).rules assessed),
  demo "MUTWILLIGE-BEDUERFTIGKEIT-ODER-VERMOEGENSINTERESSEN" "Die mutwillige verursachte aktuelle Bedürftigkeit und der eigenständige Verstoß gegen schwere konkrete Vermögensinteressen sind verschiedene Wege. Ein fehlender Ursachebezug und unaufgeklärte Mutwilligkeit führen zu unterschiedlichen Befunden."
    ([induced,unrelatedNeed,disregarded,caredForButUnknown].flatMap fun item => (one item).rules assessed),
  demo "LAENGERE-PFLICHTVERLETZUNG-VOR-TRENNUNG-ODER-SCHWERES-FEHLVERHALTEN" "Geprüft werden getrennt eine gröbliche Verletzung der Familienunterhaltspflicht noch vor der Trennung, ein offensichtlich schweres zurechenbares Fehlverhalten und ein anderer konkret gleich schwerer Grund. Die Gleichmarke vor Trennung erfordert eine rechtlich belegte Reihenfolge."
    ([neglected,sameTick,laterBreach,misconduct,notAttributable,equivalent,insufficientWeight].flatMap fun item => (one item).rules assessed),
  demo "VERSAGUNG-HERABSETZUNG-BEFRISTUNG-UND-BELEGKOLLISION" "Versagung, Herabsetzung und Befristung werden einzeln unter Beachtung der Kindesbelange geprüft. In einer bewusst widersprüchlichen Akte sind Versagung und fortgeltende Herabsetzung im selben Umfang als tatsächlich wirksam erfasst. Der Vergleich meldet 0 gegenüber 62.500 Cent. Eine bloß erwogene Versagung löst dies nicht aus."
    (([denyClaim,lowerAmount,lapse,notYetLapsed,onlyConsidered,endsButChildNeeds].flatMap (·.rules (one partnership) assessed)) ++
      conflictRules [denyClaim,lowerAmount] (one partnership) assessed)]

def package : Package := ⟨"post-divorce-gross-hardship","Grobe Unbilligkeit und konkret begründete Unterhaltsbeschränkungen nach § 1579 BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceGrossHardshipCases
