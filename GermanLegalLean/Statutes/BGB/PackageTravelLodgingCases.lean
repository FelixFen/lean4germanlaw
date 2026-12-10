import GermanLegalLean.Statutes.BGB.PackageTravelLodging
import GermanLegalLean.Statutes.BGB.PackageTravelUnilateralChangesCases

namespace GermanLegalLean.BGB.PackageTravelLodgingCases

open PackageTravelContracts (caseFor finding)
open PackageTravelContractCases (tick event rider openIssue)
open PackageTravelUnilateralChangesCases (day expedition booking schedule)
open PackageTravelLodging

def obstacle : ReturnObstacle := ⟨rider.id,expedition.traveller,"Rückbeförderung R7",.placeOfDeparture "Lübeck",
  event "Geschuldete Rückbeförderung fällt aus" (40 * day),
  ⟨rider.id,rider.organiser,event "Außergewöhnliche Sperrung" (39 * day),.yes,.yes⟩,
  .yes,.yes,.yes⟩
def roomNeeded : NeededLodging := ⟨rider.id,obstacle.scheduledReturn,.found 6,.yes⟩
def noProtection : Protection := ⟨.excluded .yes,.excluded .yes,.unknown,.yes⟩
def knowledge : EarlyKnowledge := ⟨rider.id,expedition.traveller,rider.organiser,
  event "Mitteilung besonderer Bedürfnisse genau 48 Stunden vor Start" (33 * day),.yes⟩
def laterKnowledge : EarlyKnowledge :=
  {knowledge with knew := event "Mitteilung erst kurz nach der gesetzlichen Grenze" (33 * day + 1)}
def extended (p : ProtectedGroup) : Protection := ⟨.excluded .yes,p,.found knowledge,.yes⟩
def limited : Protection := extended (.impairedMobility .yes)
def companion : Protection := extended (.accompaniesMobilityLimitedPerson "Zweite Reisende" .yes .yes)
def pregnancyProtection : Protection := extended (.pregnant .yes)
def minorProtection : Protection := extended (.unaccompaniedMinor (.found 17) .yes)
def medicalProtection : Protection := extended (.medical .yes)
def assessedUnionObligation : UnionObligation := ⟨rider.id,obstacle.scheduledReturn,
  "Hypothetisches Fallrecht: eine für diesen Leistungserbringer unbefristete EU-Pflicht",
  "Erbringender Beförderer B9",expedition.traveller,.yes,.yes,.found .notLimited⟩
def unionExtends : Protection :=
  {noProtection with union := .documented assessedUnionObligation .yes}
def limitedUnion : Protection :=
  {noProtection with union := .documented {assessedUnionObligation with period := .found (.nights 4)} .yes}
def uncertainProvider : UnionObligation :=
  {assessedUnionObligation with directlyApplicableAndAssignedToProviderForThisPerson := .unknown}
def uncertainUnion : Protection := {noProtection with union := .documented uncertainProvider .yes}
def room : LodgingChoice := ⟨rider.id,obstacle.scheduledReturn,"Konkrete Notunterkunft N3",.yes,.yes,.unknown⟩
def bill : LodgingBill := ⟨rider.id,obstacle.scheduledReturn,3,.found 6900,.found 5800,.yes⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 48000000

theorem ordinary_lodging_is_due_only_for_required_nights_after_qualifying_failure_of_contracted_return :
    (obstacle.qualifies booking expedition).established ∧
    (roomNeeded.costBearingOwedFor obstacle noProtection booking schedule expedition 3).established ∧
    (roomNeeded.costBearingOwedFor obstacle noProtection booking schedule expedition 4).established false ∧
    (roomNeeded.costBearingOwedFor obstacle noProtection booking schedule expedition 0).established false ∧
    ({roomNeeded with requiredNights := .found 2}.costBearingOwedFor obstacle noProtection booking schedule expedition 3).established false ∧
    (roomNeeded.costBearingOwedFor {obstacle with returnWasIncludedInThisContract := .no}
      noProtection booking schedule expedition 3).established false ∧
    (roomNeeded.costBearingOwedFor {obstacle with impossibleBecauseOfThoseCircumstances := .no}
      noProtection booking schedule expedition 3).established false := by decide

theorem the_eu_route_is_independent_and_its_outer_margins_can_remain_open :
    (roomNeeded.costBearingOwedFor obstacle unionExtends booking schedule expedition 4).established ∧
    (roomNeeded.costBearingOwedFor obstacle limitedUnion booking schedule expedition 4).established ∧
    openIssue (roomNeeded.costBearingOwedFor obstacle limitedUnion booking schedule expedition 5) ∧
    (roomNeeded.costBearingOwedFor obstacle unionExtends booking schedule expedition 7).established false ∧
    openIssue (roomNeeded.costBearingOwedFor obstacle uncertainUnion booking schedule expedition 4) ∧
    (roomNeeded.costBearingOwedFor obstacle {noProtection with union := .unknown} booking schedule expedition 3).established :=
  by decide

theorem statutory_protected_groups_require_early_actual_knowledge_of_their_specific_needs :
    (roomNeeded.costBearingOwedFor obstacle limited booking schedule expedition 4).established ∧
    (roomNeeded.costBearingOwedFor obstacle companion booking schedule expedition 4).established ∧
    (roomNeeded.costBearingOwedFor obstacle pregnancyProtection booking schedule expedition 4).established ∧
    (roomNeeded.costBearingOwedFor obstacle minorProtection booking schedule expedition 4).established ∧
    (roomNeeded.costBearingOwedFor obstacle medicalProtection booking schedule expedition 4).established ∧
    (roomNeeded.costBearingOwedFor obstacle (extended (.unaccompaniedMinor (.found 18) .yes))
      booking schedule expedition 4).established false ∧
    (roomNeeded.costBearingOwedFor obstacle (extended (.unaccompaniedMinor (.found 17) .no))
      booking schedule expedition 4).established false ∧
    (roomNeeded.costBearingOwedFor obstacle {medicalProtection with knowledge := .found laterKnowledge}
      booking schedule expedition 4).established false ∧
    openIssue (roomNeeded.costBearingOwedFor obstacle {medicalProtection with knowledge := .unknown}
      booking schedule expedition 4) := by decide

theorem matching_lodging_where_possible_differs_from_the_actual_financial_amount :
    (room.complies roomNeeded obstacle noProtection booking schedule expedition 3).established ∧
    ({room with comparableToContractualLodging := .no,adequateFallbackIfNoComparableLodging := .yes}.complies
      roomNeeded obstacle noProtection booking schedule expedition 3).established false ∧
    ({room with
      comparableToContractualLodging := .no
      comparableLodgingReasonablyAvailable := .no
      adequateFallbackIfNoComparableLodging := .yes}.complies roomNeeded obstacle noProtection booking schedule expedition 3).established ∧
    bill.maximumCents roomNeeded obstacle noProtection booking schedule expedition = some 5800 ∧
    ({bill with night := 4}.maximumCents roomNeeded obstacle noProtection booking schedule expedition) = none ∧
    ({bill with night := 4}.maximumCents roomNeeded obstacle unionExtends booking schedule expedition) = some 5800 := by decide

private def caseWith (id description : String) (p : Protection) (r : ReturnObstacle := obstacle) : PackageCase :=
  caseFor expedition id description [
    finding expedition "return-impossible-through-extraordinary-circumstances" [lodgingSource]
      "Die vertragliche Rückbeförderung ist wegen festgestellter unvermeidbarer außergewöhnlicher Umstände unmöglich."
      (r.qualifies booking expedition),
    finding expedition "stay-cost-for-ordinary-third-night" [lodgingSource]
      ((bill.maximumCents roomNeeded r p booking schedule expedition).elim
        "Die dritte notwendige Nacht liegt in der gewöhnlichen Kostentragung."
        (fun cents => s!"Die dritte notwendige Nacht kostet im erforderlichen und belegten Umfang {cents} Cent."))
      (roomNeeded.costBearingOwedFor r p booking schedule expedition 3),
    finding expedition "protected-cost-bearing-extends-to-fourth-night" [limitSource]
      "Die tatsächliche notwendige vierte Nacht fällt wegen einer Ausnahme in die Kostentragung."
      (roomNeeded.costBearingOwedFor r p booking schedule expedition 4),
    finding expedition "longer-direct-union-provider-obligation" [unionSource]
      "Der unmittelbar verpflichtete Leistungserbringer muss Beherbergung über die gewöhnliche Grenze hinaus anbieten oder finanzieren."
      (p.union.covers r booking expedition 4),
    finding expedition "protected-group-with-forty-eight-hour-notice" [noticeSource,mobilitySource,pregnancySource,minorSource,careSource]
      "Eine gesetzlich geschützte Gruppe und Kenntnis des Veranstalters über diese Bedürfnisse mindestens 48 Stunden vor Reisebeginn sind belegt."
      (p.personal booking schedule expedition)]

def cases : List PackageCase := [
  caseWith "651k-RUECKBEFOERDERUNG-DRITTE-STATT-VIERTE-NACHT" "Die Rückbeförderung ist unmöglich. Ohne besondere Schutzgründe besteht die gewöhnliche Grenze von drei notwendigen Nächten."
    noProtection,
  caseWith "651k-KEINE-VERTRAGLICHE-RUECKBEFOERDERUNG" "Die bezeichnete Rückbeförderung gehört nicht zum Pauschalreisevertrag."
    noProtection {obstacle with returnWasIncludedInThisContract := .no},
  caseWith "651k-UNIONSRECHTLICHE-LAENGERE-PFLICHT" "Als synthetische Prämisse ist eine unmittelbar anwendbare und im Fall längere Betreiberpflicht festgestellt."
    unionExtends,
  caseWith "651k-BEWEGUNGSEINSCHRAENKUNG-48-STUNDEN" "Die besondere Mobilitätsbeeinträchtigung ist rechtlich festgestellt und wurde genau 48 Stunden vor Beginn mitgeteilt."
    limited,
  caseWith "651k-BEGLEITPERSON-EINGESCHRAENKTE-MOBILITAET" "Die Reisende begleitet eine Person mit bestätigter Mobilitätseinschränkung. Ihre Bedürfnisse sind rechtzeitig gemeldet."
    companion,
  caseWith "651k-SCHWANGERSCHAFT-RECHTZEITIG-BEKANNT" "Die frühestmögliche Mitteilung betrifft den besonderen Bedarf der schwangeren Reisenden."
    pregnancyProtection,
  caseWith "651k-UNBEGLEITET-MINDERJAEHRIG" "Der unbegleitet reisende Minderjährige ist rechtlich siebzehn. Der Veranstalter kennt den Bedarf rechtzeitig."
    minorProtection,
  caseWith "651k-BESONDERE-MEDIZINISCHE-BETREUUNG" "Besondere Betreuung ist notwendig und dem Veranstalter rechtzeitig bekannt."
    medicalProtection,
  caseWith "651k-MITTEILUNG-JUENGER-ALS-48-STUNDEN" "Auch die Mitteilung kurz nach der bestätigten Stundengrenze ist für diese Ausnahme zu spät."
    {medicalProtection with knowledge := .found laterKnowledge},
  caseWith "651k-MITTEILUNG-BESONDERER-BEDUERFNISSE-OFFEN" "Ob dem Veranstalter die besonderen Bedürfnisse tatsächlich bekanntgegeben wurden, bleibt offen."
    {medicalProtection with knowledge := .unknown}]

end GermanLegalLean.BGB.PackageTravelLodgingCases
