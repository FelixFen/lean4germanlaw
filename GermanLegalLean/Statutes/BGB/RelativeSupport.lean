import GermanLegalLean.Statutes.BGB.FamilySupport

namespace GermanLegalLean.BGB.RelativeSupport

open FamilySupport
open KinshipAndParentage (KinshipFacts)

abbrev lineSource := "bgb.1601.1.mutual-maintenance-obligation-of-lineal-relatives"
abbrev needSource := "bgb.1602.1.1.inability-to-maintain-oneself"
abbrev minorSource := "bgb.1602.2.1.minor-may-claim-against-parents-despite-having-capital"
abbrev capacitySource := "bgb.1603.1.1.adequate-own-maintenance-and-other-obligations-limit-duty"
abbrev allResourcesSource := "bgb.1603.2.1.parents-in-need-use-all-available-means-equitably-for-themselves-and-children"
abbrev equivalentSource := "bgb.1603.2.2.unmarried-adult-under-twenty-one-in-parental-household-and-general-school"
abbrev otherRelativeSource := "bgb.1603.2.3.enhanced-obligation-excluded-by-a-different-liable-relative"
abbrev ownCapitalSource := "bgb.1603.2.3.enhanced-obligation-excluded-by-childs-principal-sufficient-for-maintenance"

structure Key where
  caseId : String
  creditor : String
  debtor : String
  portion : String
  deriving Repr, BEq, DecidableEq

structure Review where
  key : Key
  claimedAt : Tick
  examinedAt : Tick
  pinnedRulesApply : Evidence := .unknown
  deriving Repr

def Review.bound (r : Review) (source : String) : Guard := .all [
  .check "Unterhaltssache, Berechtigter, Verpflichteter, konkreter Anspruchsteil und Vergleichszeit sind identifiziert"
    (!r.key.caseId.isEmpty && !r.key.creditor.isEmpty && !r.key.debtor.isEmpty &&
      r.key.creditor != r.key.debtor && !r.key.portion.isEmpty && r.claimedAt ≤ r.examinedAt),
  fact source "Die räumlich und zeitlich zugeordnete gepinnte BGB-Fassung gilt für diesen gesetzlichen Unterhalt"
    r.pinnedRulesApply]

structure AtClaim where
  key : Key
  atTime : Tick
  deriving Repr, BEq

def Review.context (r : Review) : AtClaim := ⟨r.key,r.claimedAt⟩

def AtClaim.matches (a : AtClaim) (r : Review) : Bool := a == r.context

structure Measured where
  context : AtClaim
  cents : Nat
  correctlyAssessedForThisPart : Evidence := .unknown
  deriving Repr

def Measured.checked (m : Measured) (r : Review) (source label : String) : Guard :=
  if !m.context.matches r then gap source (label ++ " ist demselben Anspruchsteil und Zeitpunkt zugeordnet")
  else fact source (label ++ s!" ist als {m.cents} Cent rechtlich bestimmt")
    (if m.correctlyAssessedForThisPart == .no then .unknown else m.correctlyAssessedForThisPart)

def Measured.optional (m : Measured) (r : Review) (source label : String) : Option Nat :=
  if (m.checked r source label).established then some m.cents else none

inductive Direction where
  | debtorIsAncestor | debtorIsDescendant
  deriving Repr, BEq, DecidableEq

structure Kinship where
  context : AtClaim
  family : KinshipFacts
  deriving Repr

def Kinship.lineal (k : Kinship) (r : Review) : Guard :=
  if !k.context.matches r || !((k.family.first == r.key.creditor && k.family.second == r.key.debtor) ||
      (k.family.second == r.key.creditor && k.family.first == r.key.debtor)) then
    gap lineSource "Die geklärte Verwandtschaft betrifft zu genau diesem Zeitpunkt dieselben beiden Personen"
  else .all [r.bound lineSource,
    let direct := KinshipAndParentage.lineal k.family
    if k.family.noStraightLine == .disputed || (k.family.noStraightLine == .yes && direct.established) then
      fact lineSource "Der bestätigte geradlinige Abstammungsweg und die geprüfte Verwandtschaftslage sind gegenläufig oder streitig" .disputed
    else if k.family.noStraightLine == .yes then
      .check "Eine rechtlich geprüfte geradlinige Verbindung zwischen diesen Personen ist ausgeschlossen" false
    else if k.family.straightPath.steps.isEmpty then
      gap lineSource "Ein konkret nachweisbarer geradliniger Abstammungsweg ist offen"
    else direct]

def Kinship.direction (k : Kinship) (r : Review) : Option Direction :=
  if !(k.lineal r).established then none
  else if k.family.straightPath.descendant == r.key.creditor then some .debtorIsAncestor
  else some .debtorIsDescendant

def Kinship.degree (k : Kinship) (r : Review) : Option Nat :=
  if (k.lineal r).established && (KinshipAndParentage.relevantDegreePath k.family).established then
    some (KinshipAndParentage.linealDegree k.family)
  else none

def Kinship.parentDebtor (k : Kinship) (r : Review) (source : String) : Guard :=
  let line := k.lineal r
  if !line.established then line
  else if k.direction r != some .debtorIsAncestor then .check "Die verpflichtete Person ist Elternteil dieses Kindes" false
  else match k.degree r with
  | some degree => .check "Die verpflichtete Person ist Elternteil dieses Kindes" (degree == 1)
  | none => gap source "Der für die Elternstellung maßgebliche Verwandtschaftsgrad ist bestimmt"

structure AgeEvidence where
  context : AtClaim
  completedYears : Nat
  ageWasLegallyCalculatedForThisRecipient : Evidence := .unknown
  unmarriedAtThisTime : Evidence := .unknown
  livingInHouseholdOfAtLeastOneParent : Evidence := .unknown
  attendingGeneralSchoolEducation : Evidence := .unknown
  deriving Repr

def AgeEvidence.bound (a : AgeEvidence) (r : Review) (source : String) : Guard :=
  if !a.context.matches r then gap source "Das vollendete Lebensalter ist diesem Anspruch und Zeitpunkt zugeordnet"
  else fact source s!"Das rechtlich bestimmte Lebensalter der berechtigten Person ist {a.completedYears}"
    (if a.ageWasLegallyCalculatedForThisRecipient == .no then .unknown else a.ageWasLegallyCalculatedForThisRecipient)

def AgeEvidence.minor (a : AgeEvidence) (r : Review) (source : String) : Guard := .all [
  a.bound r source,
  if (a.bound r source).established then .check "Die Person ist minderjährig" (a.completedYears < 18) else .top]

def AgeEvidence.equivalentAdult (a : AgeEvidence) (r : Review) : Guard := .all [
  a.bound r equivalentSource,
  if (a.bound r equivalentSource).established then .all [
    .check "Das volljährige Kind hat das 21. Lebensjahr noch nicht vollendet" (18 ≤ a.completedYears && a.completedYears < 21),
    fact equivalentSource "Das volljährige Kind ist unverheiratet" a.unmarriedAtThisTime,
    fact equivalentSource "Das Kind lebt im Haushalt eines Elternteils oder beider Eltern" a.livingInHouseholdOfAtLeastOneParent,
    fact equivalentSource "Das Kind befindet sich in allgemeiner Schulausbildung" a.attendingGeneralSchoolEducation]
  else .top]

structure NeedReview where
  context : AtClaim
  currentLegalNeed : Measured
  earningsFromLabor : Measured
  incomeFromAssets : Measured
  otherwiseUsableResourcesIncludingCapital : Measured
  age : Option AgeEvidence := none
  cannotMaintainSelfWithAllUsableResources : Evidence := .unknown
  minorChildInsufficientLaborAndAssetIncome : Evidence := .unknown
  deriving Repr

def NeedReview.minorWithParent (n : NeedReview) (k : Kinship) (r : Review) : Guard := .all [
  k.parentDebtor r minorSource,
  match n.age with
  | some a => a.minor r minorSource
  | none => gap minorSource "Minderjährigkeit des Kindes im Unterhaltszeitraum ist rechtlich geklärt"]

def NeedReview.accounts (n : NeedReview) (r : Review) (includeOther : Bool) : Guard × Nat :=
  let source := if includeOther then needSource else minorSource
  let base := n.currentLegalNeed.checked r source "Maßgeblicher Unterhaltsbedarf"
  let labor := n.earningsFromLabor.checked r source "Rechtlich anzurechnender Ertrag der Arbeit"
  let fruits := n.incomeFromAssets.checked r source "Rechtlich anzurechnende Einkünfte des Vermögens"
  let other := if includeOther then
    n.otherwiseUsableResourcesIncludingCapital.checked r source "Sonstige eigenständig verwertbare Mittel einschließlich des verfügbaren Vermögensstamms"
    else .top
  let measuredResources := [(labor,n.earningsFromLabor.cents),(fruits,n.incomeFromAssets.cents)] ++
    if includeOther then [(other,n.otherwiseUsableResourcesIncludingCapital.cents)] else []
  let known := measuredResources.filter (fun part => part.1.established)
  let floor := known.foldl (fun total part => total + part.2) 0
  let available := measuredResources.foldl (fun total part => total + part.2) 0
  if base.established && n.currentLegalNeed.cents ≤ floor then
    (.all (base :: .check s!"Bereits die gesichert berücksichtigten {floor} Cent decken den gesamten angegebenen Bedarf" true ::
      known.map (·.1)),0)
  else (.all (base :: measuredResources.map (·.1)),n.currentLegalNeed.cents - available)

private def reconcileDeficit (source label : String) (asserted : Evidence) (accounts : Guard) (cents : Nat) : Guard :=
  let verbal := fact source label asserted
  if asserted == .disputed then verbal
  else if accounts.established then
    if (asserted == .yes && cents == 0) || (asserted == .no && 0 < cents) then
      fact source "Rechnerisch belegte und sonstig beurteilte Deckungslücke widersprechen sich bei demselben Posten" .disputed
    else .check s!"Ein ungedeckter erforderlicher Anteil von {cents} Cent ist festgestellt" (0 < cents)
  else if asserted == .unknown then .all [accounts,verbal] else verbal

def NeedReview.ordinary (n : NeedReview) (r : Review) : Guard :=
  if !n.context.matches r then gap needSource "Die angemessene Selbstversorgung ist für diesen Anspruchsteil und Zeitpunkt geprüft"
  else
    let (accounts,deficit) := n.accounts r true
    .all [r.bound needSource,reconcileDeficit needSource "Der konkret begehrte Unterhaltsteil ist aus verfügbaren eigenen Mitteln nicht gedeckt"
      n.cannotMaintainSelfWithAllUsableResources accounts deficit]

def NeedReview.protectedMinor (n : NeedReview) (k : Kinship) (r : Review) : Guard :=
  if !n.context.matches r then gap minorSource "Die selbst verfügbaren Mittel des minderjährigen Kindes sind für diesen Teil geprüft"
  else
    let (accounts,deficit) := n.accounts r false
    .all [n.minorWithParent k r,
      reconcileDeficit minorSource "Einkünfte des Vermögens und Erträge der Arbeit reichen für diesen minderjährigen Bedarf nicht"
        n.minorChildInsufficientLaborAndAssetIncome accounts deficit]

def NeedReview.needy (n : NeedReview) (k : Kinship) (r : Review) : Guard :=
  .all [k.lineal r,.any [n.ordinary r,n.protectedMinor k r]]

def NeedReview.shortfall (n : NeedReview) (k : Kinship) (r : Review) : Option Nat :=
  if !n.context.matches r || !(k.lineal r).established then none
  else
    let special := n.minorWithParent k r
    let (regularData,regularAmount) := n.accounts r true
    let (protectedData,protectedAmount) := n.accounts r false
    let ordinary := n.ordinary r
    let minor := n.protectedMinor k r
    if special.established && protectedData.established && (minor.established || minor.established false) then
      if protectedAmount == 0 && ordinary.gaps.any (·.evidence == .disputed) then none else some protectedAmount
    else if special.established false && regularData.established && (ordinary.established || ordinary.established false) then some regularAmount
    else if regularData.established && protectedData.established && regularAmount == protectedAmount &&
      (ordinary.established || ordinary.established false) && (minor.established || minor.established false) then some regularAmount
    else none

structure CapacityReview where
  context : AtClaim
  usableNetMeansOfTheDebtor : Measured
  ownAdequateMaintenance : Measured
  otherLegallyRelevantObligations : Measured
  cannotMeetTheEntireNeedWithoutRiskToOwnAdequateMaintenance : Evidence := .unknown
  deriving Repr

def CapacityReview.room (a : CapacityReview) (r : Review) : Guard × Nat :=
  if !a.context.matches r then (gap capacitySource "Die Leistungsfähigkeit betrifft denselben Schuldner, Unterhalt und Zeitpunkt",0)
  else (.all [r.bound capacitySource,
    a.usableNetMeansOfTheDebtor.checked r capacitySource "Verfügbare Nettoeinkünfte und verwertbare Mittel des Schuldners",
    a.ownAdequateMaintenance.checked r capacitySource "Angemessener Eigenbedarf",
    a.otherLegallyRelevantObligations.checked r capacitySource "Sonstige rechtlich zu berücksichtigende Zahlungspflichten"],
    a.usableNetMeansOfTheDebtor.cents - (a.ownAdequateMaintenance.cents + a.otherLegallyRelevantObligations.cents))

def CapacityReview.insufficient (a : CapacityReview) (n : NeedReview) (k : Kinship) (r : Review) : Guard :=
  if !a.context.matches r then gap capacitySource "Leistungsfähigkeit wird im konkret begehrten Anspruchsteil berechnet"
  else
    let (measured,capacity) := a.room r
    .all [n.needy k r,
      match n.shortfall k r with
      | some need => reconcileDeficit capacitySource "Der festgestellte Bedarf übersteigt die gewöhnliche Leistungsfähigkeit"
          a.cannotMeetTheEntireNeedWithoutRiskToOwnAdequateMaintenance measured (need - capacity)
      | none => fact capacitySource "Der Verpflichtete kann den konkret begehrten Teil ohne Gefährdung des angemessenen Eigenunterhalts nicht vollständig decken"
          a.cannotMeetTheEntireNeedWithoutRiskToOwnAdequateMaintenance]

def CapacityReview.ordinaryPayable (a : CapacityReview) (n : NeedReview) (k : Kinship) (r : Review) : Option Nat :=
  let (measured,capacity) := a.room r
  let assessment := a.insufficient n k r
  if measured.established && (assessment.established || assessment.established false) then
    (n.shortfall k r).map (min capacity)
  else none

structure EnhancedParentalReview where
  context : AtClaim
  otherRelativeLegallyObligatedForThisPortion : Evidence := .unknown
  maintenanceOfThisChildCanBeProvidedFromItsPrincipal : Evidence := .unknown
  allCurrentlyAvailableMeansForParentAndChildren : Option Measured := none
  deriving Repr

def EnhancedParentalReview.qualifyingChild (n : NeedReview) (k : Kinship) (r : Review) : Guard :=
  .all [k.parentDebtor r allResourcesSource,
    match n.age with
    | some age => .any [age.minor r allResourcesSource,age.equivalentAdult r]
    | none => gap allResourcesSource "Minderjährigkeit oder die gesetzlichen Voraussetzungen für ein gleichgestelltes volljähriges Kind sind geklärt"]

def EnhancedParentalReview.base (e : EnhancedParentalReview) (a : CapacityReview) (n : NeedReview)
    (k : Kinship) (r : Review) : Guard :=
  if !e.context.matches r then gap allResourcesSource "Die gesteigerte Elternpflicht betrifft denselben Unterhaltsteil und Zeitpunkt"
  else .all [qualifyingChild n k r,a.insufficient n k r]

def EnhancedParentalReview.otherRelative (e : EnhancedParentalReview) (r : Review) : Guard :=
  if !e.context.matches r then gap otherRelativeSource "Die andere Verwandtenpflicht ist dem konkret geprüften Kind zugeordnet"
  else fact otherRelativeSource "Ein anderer Verwandter ist für genau diesen Unterhaltsteil rechtlich zur Leistung verpflichtet"
    e.otherRelativeLegallyObligatedForThisPortion

def EnhancedParentalReview.capital (e : EnhancedParentalReview) (r : Review) : Guard :=
  if !e.context.matches r then gap ownCapitalSource "Der Vermögensstamm gehört zum bezeichneten Kind und Bedarf"
  else fact ownCapitalSource "Die in Frage stehende Versorgung des Kindes kann rechtlich aus dem verwertbaren Vermögensstamm bestritten werden"
    e.maintenanceOfThisChildCanBeProvidedFromItsPrincipal

def EnhancedParentalReview.owesEqualUse (e : EnhancedParentalReview) (a : CapacityReview) (n : NeedReview)
    (k : Kinship) (r : Review) : Guard := .all [
  e.base a n k r,.deny (e.otherRelative r),.deny (e.capital r)]

def EnhancedParentalReview.pool (e : EnhancedParentalReview) (a : CapacityReview) (n : NeedReview)
    (k : Kinship) (r : Review) : Option Nat := do
  let means ← e.allCurrentlyAvailableMeansForParentAndChildren
  if !(e.owesEqualUse a n k r).established then none
  else means.optional r allResourcesSource "Alle rechtlich verfügbaren Mittel für Elternteil und Kinder"

def rules (k : Kinship) (n : NeedReview) (a : CapacityReview) (e : EnhancedParentalReview) (r : Review) : List (Branch String) :=
  let key := r.key.portion
  let when := some r.claimedAt
  let ordinary := a.ordinaryPayable n k r
  let pool := e.pool a n k r
  [emit "lineal-kinship-is-a-basis-for-family-maintenance" key
    "Zwischen den konkret bestimmten Verwandten in gerader Linie besteht die gesetzliche Unterhaltsbeziehung."
    [lineSource] (k.lineal r) when,
  emit "qualifying-inability-to-maintain-oneself" key
    "Der Berechtigte hat im berücksichtigungsfähigen Umfang einen nicht selbst gedeckten Unterhaltsbedarf."
    [needSource,minorSource] (n.needy k r) when,
  emit "minor-to-parent-can-claim-despite-principal" key
    "Der Bedarf des Minderjährigen ist im Verhältnis zu seinen Eltern aus Arbeitserträgen und Vermögenseinkünften nicht ausreichend gedeckt."
    [minorSource] (n.protectedMinor k r) when,
  emit "regular-ability-does-not-cover-the-entire-need" key
    "Der konkret geprüfte Unterhalt kann im gewöhnlichen Rahmen ohne Gefährdung des angemessenen Eigenunterhalts nicht vollständig geleistet werden."
    [capacitySource] (a.insufficient n k r) when,
  emit "regular-quantified-payment-under-personal-capacity" key
    (match ordinary with | some amount => s!"Nach den gewöhnlichen Leistungsfähigkeitsregeln sind {amount} Cent tragbar."
                         | none => "Der nach gewöhnlichen Leistungsfähigkeitsregeln bezifferte Teil ist festgestellt.")
    [capacitySource] (if ordinary.isSome then .top else gap capacitySource "Gewöhnlicher konkreter Zahlbetrag bestimmt") when,
  emit "adult-child-has-equal-status-for-enhanced-parental-duty" key
    "Das volljährige unverheiratete Kind ist bei weniger als 21 vollendeten Lebensjahren, elterlichem Haushalt und allgemeiner Schulausbildung gleichgestellt."
    [equivalentSource] (.all [k.parentDebtor r equivalentSource,
      match n.age with | some age => age.equivalentAdult r | none => gap equivalentSource "Rechtlich bestimmtes Alter und Gleichstellung"]) when,
  emit "a-liable-relative-excludes-the-increased-obligation-in-this-portion" key
    "Die gesteigerte Pflicht tritt hier wegen eines anderen unterhaltspflichtigen Verwandten nicht ein."
    [otherRelativeSource] (.all [e.base a n k r,e.otherRelative r]) when,
  emit "childs-usable-principal-excludes-the-increased-obligation-in-this-portion" key
    "Die gesteigerte Pflicht tritt hier wegen hinreichenden verwertbaren Vermögensstamms des Kindes nicht ein."
    [ownCapitalSource] (.all [e.base a n k r,e.capital r]) when,
  emit "parents-must-use-the-jointly-available-means-equitably" key
    (match pool with | some amount => s!"Der Elternteil hat die konkret verfügbaren {amount} Cent gleichmäßig für sich und die Kinder einzusetzen."
                     | none => "Der Elternteil hat die verfügbaren Mittel gleichmäßig für sich und die Kinder einzusetzen.")
    [allResourcesSource,equivalentSource,otherRelativeSource,ownCapitalSource] (e.owesEqualUse a n k r) when]

end GermanLegalLean.BGB.RelativeSupport
