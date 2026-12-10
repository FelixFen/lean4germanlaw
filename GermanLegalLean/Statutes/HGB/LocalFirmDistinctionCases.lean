import GermanLegalLean.Statutes.HGB.LocalFirmDistinction
import GermanLegalLean.Statutes.HGB.CommercialFirmCases

namespace GermanLegalLean.HGB.LocalFirmDistinction

namespace Examples

def north : Locality := ⟨"Leipzig-Nord","Leipzig","Sachsen"⟩
def west : Locality := ⟨"Leipzig-West","Leipzig","Sachsen"⟩
def adjacent : Locality := ⟨"Markkleeberg","Markkleeberg","Sachsen"⟩
def personal : PersonalName := ⟨"Eva Marie","Brandt"⟩

def proposal : NameProposal :=
  let merchant := CommercialFirm.Examples.adopted
  let operation := merchant.operation
  ⟨⟨⟨operation.business.operator,operation.atTime,operation.pinnedVersionApplies⟩,
      "Eva Marie Brandt Anlagenbau e.K.",operation.business.operator,.yes,.individualised .yes⟩,
    north,"Eva Marie Brandt e.K.",some personal,false,.yes⟩

def older : Comparison :=
  ⟨proposal.baseName,"Voreingetragene Inhaberin",west,.separate,.commercial,
    .occurred ⟨date("2023-01-02"),0⟩,.yes,.yes,some personal⟩

def clash : NameProposal :=
  { proposal with candidate := { proposal.candidate with firm := proposal.baseName }, qualifyingAddition := .no }

def stillConfusable : Comparison := { older with clearlyDifferent := .no }
def unresolvedSimilarity : Comparison := { older with clearlyDifferent := .unknown }
def distant : Comparison := { older with locality := adjacent }
def sameHolder : Comparison := { older with holder := proposal.candidate.legalHolder }
def otherRegister : Comparison := { older with register := .other }
def ended : Comparison := { older with stillExists := .no }
def notEntered : Comparison := { older with registered := .absent }
def later : Comparison := { older with registered := .occurred ⟨date("2027-01-01"),0⟩ }
def sameMunicipality : Comparison := { older with territorial := .unresolved }

def landRule : LandDesignation :=
  ⟨"Sachsen",north,adjacent,.yes,.yes,.occurred ⟨date("2022-01-01"),0⟩,.absent⟩

def joined : Comparison := { distant with territorial := .designated landRule }
def joinedInFuture : Comparison :=
  { distant with territorial := .designated { landRule with effective := .occurred ⟨date("2027-01-01"),0⟩ } }
def ruleRepealed : Comparison :=
  { distant with territorial := .designated { landRule with repealed := .occurred ⟨date("2024-01-01"),0⟩ } }
def wrongPair : Comparison := { distant with territorial := .designated { landRule with second := west } }
def noNeighbours : Comparison := { distant with territorial := .designated { landRule with neighbouring := .no } }
def ruleOpen : Comparison := { distant with territorial := .unresolved }

def branchProposal : NameProposal := { proposal with namesUsed := none, branch := true }
def undifferentiatedBranch : NameProposal := { clash with namesUsed := none, branch := true }
def similarBase : Comparison := { older with firm := "Eva Brandt e.K.", clearlyDifferent := .no }
def otherGivenName : Comparison := { older with namesUsed := some { personal with givenNames := "Eva" } }

def review (p : NameProposal) (alternatives : List Comparison) (complete : Evidence := .yes) : Review :=
  ⟨p,alternatives,complete⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem checks_every_prior_local_entry_and_preserves_an_open_search :
    (review proposal [older]).distinctFromAllLocalEntries.established ∧
    (review clash [older]).distinctFromAllLocalEntries.established false ∧
    (review proposal [older,stillConfusable]).distinctFromAllLocalEntries.established false ∧
    (review clash [sameHolder, ended, later, notEntered, otherRegister, distant]).distinctFromAllLocalEntries.established ∧
    (review clash [{ older with register := .association }]).distinctFromAllLocalEntries.established false ∧
    (review clash [{ older with register := .company }]).distinctFromAllLocalEntries.established false ∧
    !((review proposal [] .unknown).distinctFromAllLocalEntries.established ||
      (review proposal [] .unknown).distinctFromAllLocalEntries.established false) := by decide

theorem namesake_addition_requires_same_given_names_and_an_effective_distinction :
    (older.needsNamesakeAddition proposal).established ∧ (older.namesakeAdditionSuffices proposal).established ∧
    (older.namesakeAdditionSuffices clash).established false ∧ (stillConfusable.namesakeAdditionSuffices proposal).established false ∧
    (otherGivenName.needsNamesakeAddition proposal).established false ∧ (distant.needsNamesakeAddition proposal).established false := by decide

theorem branch_with_identical_prior_firm_requires_a_distinguishing_addition :
    (older.needsBranchAddition branchProposal).established ∧ (older.branchAdditionSuffices branchProposal).established ∧
    (older.branchAdditionSuffices undifferentiatedBranch).established false ∧
    (similarBase.needsBranchAddition branchProposal).established false ∧
    (older.needsBranchAddition proposal).established false := by decide

theorem land_designation_covers_only_the_specified_neighbours_while_in_force :
    (landRule.applies north adjacent proposal.candidate.assessment.asOf).established ∧
    (landRule.applies adjacent north proposal.candidate.assessment.asOf).established ∧
    (review clash [joined]).distinctFromAllLocalEntries.established false ∧
    (review clash [joinedInFuture, ruleRepealed, wrongPair, noNeighbours]).distinctFromAllLocalEntries.established ∧
    (review clash [sameMunicipality]).distinctFromAllLocalEntries.established false ∧
    !((review clash [ruleOpen]).distinctFromAllLocalEntries.established ||
      (review clash [ruleOpen]).distinctFromAllLocalEntries.established false) := by decide

private def row (id details : String) (p : NameProposal) (compared : List Comparison) (complete : Evidence := .yes) : BGB.PackageCase :=
  let assessment := p.candidate.assessment
  let entry := compared.head?
  let condition (f : Comparison → Guard) := (entry.map f).getD .bottom
  ⟨"hgb-local-firm-distinction-" ++ id,details,[
    assessment.finding distinctionSource [distinctionSource]
      "Die neue Firma unterscheidet sich deutlich von allen örtlich maßgeblichen Voreintragungen"
      (review p compared complete).distinctFromAllLocalEntries,
    assessment.finding namesakeSource [namesakeSource]
      "Wegen gleicher Personennamen ist ein unterscheidender Zusatz erforderlich" (condition (·.needsNamesakeAddition p)),
    assessment.finding (namesakeSource ++ ".suffices") [namesakeSource]
      "Der Zusatz zur gleichnamigen Personenfirma unterscheidet deutlich" (condition (·.namesakeAdditionSuffices p)),
    assessment.finding branchSource [branchSource]
      "Die Zweigniederlassung benötigt wegen gleichlautender Voreintragung einen Zusatz" (condition (·.needsBranchAddition p)),
    assessment.finding (branchSource ++ ".suffices") [branchSource]
      "Der Zusatz in der Zweigniederlassungsfirma unterscheidet deutlich" (condition (·.branchAdditionSuffices p)),
    assessment.finding stateSource [stateSource]
      "Eine wirksame Landesbestimmung verbindet beide Vergleichsorte"
      (condition fun c => c.territorial.expands p.locality c.locality assessment.asOf)],
    assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "distinct" "Der prägende Zusatz unterscheidet die Gesamtfirma von der älteren Firma in derselben Gemeinde." proposal [older],
  row "identical" "Der Name der angemeldeten Firma stimmt mit der örtlichen Voreintragung überein." clash [older],
  row "must-distinguish-from-every-entry" "Der Name unterscheidet sich von der ersten, jedoch nicht von einer weiteren örtlichen Voreintragung." proposal [older,stillConfusable],
  row "different-neighbouring-municipality" "Die gleichnamige Firma ist in einer benachbarten Gemeinde eingetragen, beide Gemeinden werden getrennt beurteilt." clash [distant],
  row "two-places-one-municipality" "Verschiedene Orte liegen in derselben Gemeinde, eine zusätzliche Landesbestimmung ist ungeklärt." clash [sameMunicipality],
  row "cooperative-register" "Der örtliche Vergleichstreffer steht im Genossenschaftsregister." clash [{ older with register := .cooperative }],
  row "civil-company-register" "Der örtliche Vergleichstreffer steht im Gesellschaftsregister." clash [{ older with register := .company }],
  row "partnership-register" "Der örtliche Vergleichstreffer steht im Partnerschaftsregister." clash [{ older with register := .partnership }],
  row "association-register" "Der örtliche Vergleichstreffer steht im Vereinsregister." clash [{ older with register := .association }],
  row "unlisted-register" "Die andere Bezeichnung stammt aus einem Register außerhalb des Katalogs." clash [otherRegister],
  row "entry-ended" "Die andere Firma ist am Prüfzeitpunkt erloschen." clash [ended],
  row "not-registered" "Die andere örtliche Firma ist am Prüfzeitpunkt noch nicht eingetragen." clash [notEntered],
  row "later-entry" "Die andere Eintragung erfolgt erst nach dem Prüfzeitpunkt." clash [later],
  row "same-holder" "Der Treffer betrifft eine Eintragung derselben Unternehmensträgerin." clash [sameHolder],
  row "search-incomplete" "Die vorgelegte Suche deckt die örtlichen Register noch nicht vollständig ab." proposal [] .unknown,
  row "similarity-open" "Die Firmen lauten verschieden, die rechtliche Bewertung der deutlichen Unterscheidbarkeit ist ungeklärt." proposal [unresolvedSimilarity],
  row "namesake-without-addition" "Beide örtlichen Kaufleute führen alle gleichen Vornamen und denselben Familiennamen, die neue Firma enthält keinen Zusatz." clash [older],
  row "namesake-weak-addition" "Der Zusatz zur gleichnamigen Personenfirma unterscheidet die Gesamtfirmen nicht hinreichend." proposal [stillConfusable],
  row "one-given-name-different" "Die Kaufleute haben unterschiedliche Vornamen, der besondere Namensgleichheitstatbestand greift nicht." proposal [otherGivenName],
  row "branch-with-addition" "Die Zweigniederlassung erhält einen deutlich unterscheidenden Zusatz zur gleichlautenden eingetragenen Firma." branchProposal [older],
  row "branch-no-addition" "Die Zweigniederlassung soll am Ort der Voreintragung unter gleichem Wortlaut ohne Zusatz auftreten." undifferentiatedBranch [older],
  row "branch-only-similar" "Der Wortlaut der anderen Firma ist ähnlich, aber verschieden." branchProposal [similarBase],
  row "land-designation-in-force" "Eine wirksame Landesbestimmung verbindet beide benachbarten Gemeinden am Prüfzeitpunkt." clash [joined],
  row "land-designation-future" "Die Landesbestimmung tritt erst nach dem Prüfzeitpunkt in Kraft." clash [joinedInFuture],
  row "land-designation-repealed" "Die frühere Landesbestimmung ist am Prüfzeitpunkt außer Kraft." clash [ruleRepealed],
  row "land-designation-wrong-pair" "Die Landesbestimmung erfasst nur ein anderes Paar von Orten." clash [wrongPair],
  row "land-designation-not-neighbours" "Der Vorlage fehlt die Voraussetzung benachbarter Orte." clash [noNeighbours],
  row "land-designation-unresolved" "Eine mögliche Landesbestimmung für die beiden Orte ist noch ungeklärt." clash [ruleOpen]
]

end Examples

def package : BGB.Package :=
  ⟨"local-firm-distinction","Örtliche Unterscheidbarkeit neuer Firmen nach § 30 HGB",Examples.cases⟩

end GermanLegalLean.HGB.LocalFirmDistinction
