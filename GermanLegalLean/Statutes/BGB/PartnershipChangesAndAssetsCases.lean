import GermanLegalLean.Statutes.BGB.PartnershipChangesAndAssets
import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeatCases

namespace GermanLegalLean.BGB.PartnershipChangesAndAssetsCases

open PartnershipFormationAndSeat PartnershipMemberContributions PartnershipChangesAndAssets
open PartnershipFormationAndSeatCases (subject formation active rebutted time foundingMembers isOpen)
open Std.Internal (Rat mkRat)

def interestA := "Der bisherige Anteil Almas"
def interestB := "Der bisherige Anteil Béas"
def interestC := "Der bisherige Anteil Caros"
def verifiedShares (atTime : Tick) : ShareFile := ⟨foundingMembers atTime,
  [⟨"Alma",interestA,.found (mkRat 1 2),.yes⟩,⟨"Béa",interestB,.found (mkRat 1 3),.yes⟩,⟨"Caro",interestC,.found (mkRat 1 6),.yes⟩],.yes⟩
def ordinaryShift (atTime : Tick) : DefaultReview := .noOperativeDeviation subject (.chapter .section712) atTime .yes
def withdrawal : Departure := ⟨subject,"Béa",interestB,time "Béa scheidet aus der dreiköpfigen Gesellschaft aus" 31,verifiedShares 31,.yes,.yes⟩
def added : Admission := ⟨subject,"Dani",time "Dani tritt wirksam als weiterer Gesellschafter ein" 33,.found (mkRat 1 4),verifiedShares 33,.yes,.yes⟩
def exactAmount (expected actual : Rat) : Guard := .check "Ausgangs- und Zielquoten stimmen mit dem berechneten Bruchteil überein" (actual == expected)

def provenCohortWithoutQuotas : Members := ⟨subject,35,["Alma","Béa"],.yes⟩
def endSingle : Departure := ⟨subject,"Béa",interestB,time "Béa scheidet als vorletzte Gesellschafterin aus" 35,
  ⟨provenCohortWithoutQuotas,[],.yes⟩,.yes,.yes⟩
def endMany : TerminalDeparture := ⟨subject,foundingMembers 35,time "Zwei wirkliche Austritte fallen rechtlich in denselben Endmoment" 35,
  [⟨"Béa",time "Béa scheidet im gemeinsamen Endmoment aus" 35,.yes⟩,⟨"Caro",time "Caro scheidet im gemeinsamen Endmoment aus" 35,.yes⟩],.yes,.yes⟩
def endsManyIncomplete : TerminalDeparture := {endMany with fileContainsAllLegallySimultaneousMembershipChanges := .unknown}

def contributionClaim : AssetPosition := ⟨subject,"Beitragsforderung A1",formation.founded,.contributionClaim "Alma" .yes,.yes,.yes,.unknown,.unknown⟩
def promisedAsset : AssetPosition := {contributionClaim with id := "Erwartetes Fahrzeug",origin := .paidContribution "Alma" .no}
def paidContribution : AssetPosition := {contributionClaim with id := "Übertragenes Fahrzeug",origin := .paidContribution "Alma" .yes}
def rightFor : AssetPosition := ⟨subject,"NF-1",time "Vertreter erwirbt rechtlich zugeordnetes Werkzeugrecht" 21,
  .acquiredForCompany "Tatsächlich wirksam handelnder Vertreter" .yes,.yes,.yes,.unknown,.unknown⟩
def rightBy : AssetPosition := {rightFor with id := "NF-2",origin := .acquiredByCompany .yes}
def rightAgainst : AssetPosition := {rightFor with id := "L-1",origin := .debtAgainstCompany "Lieferantin" .yes}
def otherCompany : AssetPosition := {rightBy with ref := {subject with company := "Fremde GbR"}}
def inForce (atTime : Tick) : Continuance := .stillExists subject atTime .yes
def endedByActs : Continuance := .finalDeparture endMany "Alma"
def exitLink : PenultimateExitReview := ⟨subject,"Béa",endSingle.left.name,.severance,"Abfindung zum tatsächlichen Ausscheiden",.yes⟩
def exactTime (expected actual : Tick) : Guard := .check "Die Rechtsnachfolge ist dem geprüften Zeitpunkt des Ausscheidens zugeordnet" (expected == actual)

set_option maxRecDepth 28000
set_option maxHeartbeats 100000000

theorem actual_arrivals_and_departures_change_existing_shares_only_in_the_statutory_ratio :
    (withdrawal.withAccretion active (ordinaryShift 31) "Alma" (exactAmount (mkRat 3 4))).established ∧
    (withdrawal.withAccretion active (ordinaryShift 31) "Caro" (exactAmount (mkRat 1 4))).established ∧
    (withdrawal.withAccretion active (ordinaryShift 31) "Béa" (exactAmount (mkRat 3 4))).established false ∧
    (added.withDilution active (ordinaryShift 33) "Alma" (exactAmount (mkRat 3 8))).established ∧
    (added.withDilution active (ordinaryShift 33) "Béa" (exactAmount (mkRat 1 4))).established ∧
    (added.withDilution active (ordinaryShift 33) "Caro" (exactAmount (mkRat 1 8))).established ∧
    isOpen ({added with assignedQuota := .unknown}.withDilution active (ordinaryShift 33) "Alma" (exactAmount (mkRat 3 8))) := by decide +kernel

theorem final_membership_change_can_include_multiple_leavers_and_needs_no_quota :
    (endSingle.endsWithoutLiquidation active "Alma").established ∧
    (endMany.endsWithoutLiquidation active "Alma").established ∧
    (endMany.endsWithoutLiquidation active "Béa").established false ∧
    isOpen (endsManyIncomplete.endsWithoutLiquidation active "Alma") ∧
    (endSingle.transfersEstatePosition active "Alma" contributionClaim .yes (exactTime 35)).established ∧
    (endMany.transfersEstatePosition active "Alma" rightAgainst .yes (exactTime 35)).established ∧
    (endMany.transfersEstatePosition active "Alma" rightAgainst .no (exactTime 35)).established false ∧
    (exitLink.appliesReferencedRule endSingle active "Alma" .severance).established := by decide +kernel

theorem statutory_assets_distinguish_an_unperformed_contribution_claim_actual_acquisition_and_debt :
    (contributionClaim.withinEstate active (inForce 29) 29).established ∧
    (promisedAsset.withinEstate active (inForce 29) 29).established false ∧
    (paidContribution.withinEstate active (inForce 29) 29).established ∧
    (rightFor.withinEstate active (inForce 29) 29).established ∧ (rightBy.withinEstate active (inForce 29) 29).established ∧
    (rightAgainst.withinEstate active (inForce 29) 29).established ∧
    (otherCompany.withinEstate active (inForce 29) 29).established false ∧
    (rightAgainst.withinEstate rebutted (inForce 29) 29).established false ∧
    (rightAgainst.withinEstate active endedByActs 34).established ∧
    (rightAgainst.withinEstate active endedByActs 36).established false ∧
    isOpen (rightAgainst.withinEstate active .unknown 36) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (atTime : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,desc,findings,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "712-ANTEILE-BEI-EINTRITT-UND-AUSTRITT" "Drei anfängliche Beteiligungen betragen ein Halb, ein Drittel und ein Sechstel. Die Varianten rechnen ein konkretes Ausscheiden und einen gesonderten Eintritt mit neuem Viertelanteil." 33 [
    result "anwachsung-alma" "Beim tatsächlichen Ausscheiden von Béa beträgt der Anteil von Alma drei Viertel"
      [accretionSource] (withdrawal.withAccretion active (ordinaryShift 31) "Alma" (exactAmount (mkRat 3 4))),
    result "anwachsung-caro" "Caro erhält in derselben rechtlich erfassten Variante ein Viertel"
      [accretionSource] (withdrawal.withAccretion active (ordinaryShift 31) "Caro" (exactAmount (mkRat 1 4))),
    result "verminderung" "Bei belegtem Eintritt von Dani mit einem Viertelanteil sinkt Almas bereits bestehende Quote auf drei Achtel"
      [dilutionSource] (added.withDilution active (ordinaryShift 33) "Alma" (exactAmount (mkRat 3 8))),
    result "neuer-anteil-offen" "Ohne den neuen Anteil ist dieselbe Minderung für Alma belegt" [dilutionSource]
      ({added with assignedQuota := .unknown}.withDilution active (ordinaryShift 33) "Alma" (exactAmount (mkRat 3 8)))],
  demo "712A-ERLÖSCHEN-UND-GESAMTRECHTSNACHFOLGE" "Nach tatsächlichem Ausscheiden einer oder in der getrennten Variante zweier Personen bleibt nur Alma. Die vor der Änderung bestehenden Rechtspositionen sind konkret zugeordnet, die alten Beteiligungsquoten für diesen Endzustand bleiben offen." 35 [
    result "eine-verbleibende" "Mit nur einer verbliebenen Person erlischt die Gesellschaft ohne Liquidation"
      [endsSource] (endSingle.endsWithoutLiquidation active "Alma"),
    result "zwei-gleichzeitig" "Zwei effektiv gleichzeitige rechtliche Austritte können bei nur einer übrigen Person dieselbe Folge auslösen"
      [endsSource] (endMany.endsWithoutLiquidation active "Alma"),
    result "aktivposition-geht-über" "Die konkrete Beitragsforderung geht bei Zeitpunkt 35 auf Alma über"
      [successionSource] (endSingle.transfersEstatePosition active "Alma" contributionClaim .yes (exactTime 35)),
    result "passivposition-geht-über" "Auch die bereits vor dem Ende konkret begründete Verbindlichkeit geht zu Zeitpunkt 35 auf Alma über"
      [successionSource] (endMany.transfersEstatePosition active "Alma" rightAgainst .yes (exactTime 35)),
    result "abfindungsverweis" "Die Abfindungsregel gehört bei der genau dafür bestätigten Position zum Verweis für die ausgeschiedene Person"
      [exitRulesSource] (exitLink.appliesReferencedRule endSingle active "Alma" .severance)],
  demo "713-BEITRAG-RECHT-UND-SCHULD" "Der Sachverhalt grenzt die rechtlich bestehende Beitragsforderung von einem nur versprochenen Vermögensgegenstand ab. Rechtserwerb für oder durch die Gesellschaft und ihre Verbindlichkeiten haben getrennte Nachweise." 36 [
    result "beitragspflicht-als-forderung" "Schon die konkret bestehende Beitragspflicht begründet eine Forderung im Gesellschaftsvermögen"
      [contributionsSource] (contributionClaim.withinEstate active (inForce 29) 29),
    result "versprochener-gegenstand" "Der nur versprochene und wirksam noch nicht übertragene Gegenstand gehört bereits dinglich zum Gesellschaftsvermögen"
      [contributionsSource] (promisedAsset.withinEstate active (inForce 29) 29),
    result "erwerb-für-die-gesellschaft" "Das für die rechtsfähige Gesellschaft rechtlich tatsächlich erworbene Recht gehört zu ihrem Vermögen"
      [acquiredForSource] (rightFor.withinEstate active (inForce 29) 29),
    result "erwerb-durch-die-gesellschaft" "Das von der Gesellschaft in diesem Vorgang selbst erworbene Recht gehört ihr"
      [acquiredBySource] (rightBy.withinEstate active (inForce 29) 29),
    result "passivposition" "Die konkret gegen die Gesellschaft begründete Verbindlichkeit gehört zu ihrem Gesellschaftsvermögen"
      [obligationsSource] (rightAgainst.withinEstate active (inForce 29) 29),
    result "nach-dem-erlöschen" "Dieselbe Verbindlichkeit gehört noch nach dem belegten Erlöschen zum Vermögen genau dieser Gesellschaft"
      [obligationsSource,successionSource] (rightAgainst.withinEstate active endedByActs 36)]]

def package : Package := ⟨"partnership-changes-and-assets","Anteilsänderungen, Erlöschen und Gesellschaftsvermögen nach §§ 712–713 BGB",cases⟩

end GermanLegalLean.BGB.PartnershipChangesAndAssetsCases
