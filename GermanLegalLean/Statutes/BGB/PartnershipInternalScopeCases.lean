import GermanLegalLean.Statutes.BGB.PartnershipInternalScope
import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeatCases

namespace GermanLegalLean.BGB.PartnershipInternalScopeCases

open PartnershipFormationAndSeatCases (active rebutted subject entered time isOpen)
open PartnershipMemberContributions (ChapterProvision)
open PartnershipInternalScope

def actualInterior : InternalContext := ⟨subject,35,.notEntered subject .society 35 .yes,.yes,.yes⟩
def contradictoryRegister := {actualInterior with registration := .entered entered}
def claimant : InternalRelationship := ⟨actualInterior,⟨subject,"Alma",35,.yes⟩,⟨subject,"Béa",35,.yes⟩,
  "Konkret bezeichnete Vereinbarung zwischen den beteiligten Mitgliedern",.yes⟩
def recordedProperty : AssetAssignment := ⟨actualInterior,"Werkzeug",
  time "Das Werkzeug dieses Vorhabens und der konkrete Eigentumsbeleg sind erfasst" 29,.fractional ["Alma","Béa"] .yes⟩
def heldInTrust := {recordedProperty with holder := .trusteeship "Martha" ["Alma","Béa"] .yes}

def applicableReferences : List ChapterProvision := [.section708,.section709,.section710,.section711,.section711a,.section712,
  .section714,.section715,.section715a,.section716,.section717Paragraph1,.section718]

set_option maxRecDepth 25000
set_option maxHeartbeats 95000000

theorem an_internal_association_does_not_own_assets_but_proven_members_assets_can_serve_it :
    (actualInterior.lacksOwnAssets rebutted).established ∧
    (recordedProperty.qualifiesAsOwnCompanyAsset rebutted).established false ∧
    (recordedProperty.withPrivateOwner rebutted "Alma").established ∧
    (heldInTrust.withPrivateOwner rebutted "Martha").established ∧
    (heldInTrust.withPrivateOwner rebutted "Alma").established false ∧
    isOpen (recordedProperty.qualifiesAsOwnCompanyAsset active) ∧
    isOpen (contradictoryRegister.lacksOwnAssets rebutted) := by decide +kernel

theorem internal_reference_only_covers_the_express_list_and_concrete_internal_parties :
    applicableReferences.all (fun q => (claimant.corresponding rebutted q).established) = true ∧
    (claimant.corresponding rebutted .section713).established false ∧
    (claimant.corresponding rebutted .section717Remaining).established false ∧
    (claimant.corresponding rebutted .section715b).established false ∧
    ({claimant with otherParticipant := {claimant.otherParticipant with legalMembershipAtMarker := .no}}.corresponding rebutted
      .section717Paragraph1).established false := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String := ⟨id,sources,subject.company,label,g,none⟩

def cases : List PackageCase := [
  ⟨"740-VERMÖGEN-UND-TRÄGERSCHAFT","Alma und Béa haben eine wirksame rein interne GbR. In den Varianten dienen ein anteilig privat gehaltener und ein tatsächlich treuhänderisch gehaltener Gegenstand demselben Vorhaben.",[
    result "kein-eigenes-vermögen" "Die festgestellte nicht rechtsfähige Gesellschaft hat kein eigenes Vermögen"
      [noAssetsSource] (actualInterior.lacksOwnAssets rebutted),
    result "bruchteilsrecht" "Das bestätigte private Bruchteilsrecht steht Alma als eigener privater Vermögensposition zu"
      [noAssetsSource] (recordedProperty.withPrivateOwner rebutted "Alma"),
    result "treuhänderischer-inhaber" "Der bestätigte Rechtstitel am konkret bezeichneten Gegenstand liegt bei der privaten Treuhänderin Martha"
      [noAssetsSource] (heldInTrust.withPrivateOwner rebutted "Martha"),
    result "eigenes-vermögen-trotz-innenform" "Die Innengesellschaft kann das konkret bezeichnete Werkzeug als ihr eigenes Vermögen halten"
      [noAssetsSource] (recordedProperty.qualifiesAsOwnCompanyAsset rebutted),
    result "register-und-innenangelegenheit-streitig" "Die belegte Registereintragung und die ausdrücklich gegenteilige Akte zur Innenform klären die fehlende Vermögensfähigkeit eindeutig"
      [noAssetsSource] (contradictoryRegister.lacksOwnAssets rebutted)],some 35,[],[]⟩,
  ⟨"740-ENTSPRECHENDE-VORSCHRIFTEN","Alma und Béa stehen sich als Gesellschafter in derselben konkret bestimmten Binnenfrage gegenüber. Die abschließende gesetzliche Liste erfasst nur die jeweils bezeichneten Verweisungen.",[
    result "vertragsgestaltung" "§ 708 wird für diese Innenbeziehung entsprechend geprüft" [contractsSource] (claimant.corresponding rebutted .section708),
    result "beiträge" "§ 709 wird für diese Innenbeziehung entsprechend geprüft" [contributionsSource] (claimant.corresponding rebutted .section709),
    result "mehrbelastung" "§ 710 wird für diese Innenbeziehung entsprechend geprüft" [contributionIncreaseSource] (claimant.corresponding rebutted .section710),
    result "gesellschaftsanteil" "§ 711 wird für diese Innenbeziehung entsprechend geprüft" [interestsSource] (claimant.corresponding rebutted .section711),
    result "einzelrechte" "§ 711a wird für diese Innenbeziehung entsprechend geprüft" [limitedRightsSource] (claimant.corresponding rebutted .section711a),
    result "bestand-der-beteiligten" "§ 712 wird für diese Innenbeziehung entsprechend geprüft" [changesSource] (claimant.corresponding rebutted .section712),
    result "beschlussfassung" "§ 714 wird für diese Innenbeziehung entsprechend geprüft" [resolutionsSource] (claimant.corresponding rebutted .section714),
    result "geschäftsführung" "§ 715 wird für diese Innenbeziehung entsprechend geprüft" [managementSource] (claimant.corresponding rebutted .section715),
    result "notgeschäftsführung" "§ 715a wird für diese Innenbeziehung entsprechend geprüft" [emergenciesSource] (claimant.corresponding rebutted .section715a),
    result "aufwendungen" "§ 716 wird für diese Innenbeziehung entsprechend geprüft" [reimbursementSource] (claimant.corresponding rebutted .section716),
    result "individuelle-information" "§ 717 Abs. 1 wird für diese Innenbeziehung entsprechend geprüft" [informationSource] (claimant.corresponding rebutted .section717Paragraph1),
    result "rechnungsabschluss" "§ 718 wird für diese Innenbeziehung entsprechend geprüft" [annualBalanceSource] (claimant.corresponding rebutted .section718),
    result "eigenes-gesellschaftsvermögen-aus-verweisung" "Die Liste verweist für die Innengesellschaft auf § 713 als Grundlage eigenen Gesellschaftsvermögens"
      [noAssetsSource] (claimant.corresponding rebutted .section713)],some 35,[],[]⟩]

def package : Package := ⟨"internal-partnership-scope","Privates Vermögen und binnenrechtliche Verweisungen nach § 740 BGB",cases⟩

end GermanLegalLean.BGB.PartnershipInternalScopeCases
