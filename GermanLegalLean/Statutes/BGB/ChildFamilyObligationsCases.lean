import GermanLegalLean.Statutes.BGB.ChildFamilyObligations

namespace GermanLegalLean.BGB.ChildFamilyObligationsCases

open ChildFamilyObligations
open PerformanceBreach (Occurrence)

def event (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
def isOpen (g : Guard) : Bool := !g.established && !g.established false

def familyPair : Pair := ⟨"Rahim Sommer","Ava Sommer"⟩
def parentage : ParentageAt :=
  ⟨familyPair,120,⟨familyPair.child,[⟨familyPair.parent,.yes⟩]⟩⟩
def family : FamilyAt := ⟨familyPair,120,220,.yes,some parentage⟩
def household : HouseholdAt := ⟨familyPair,"Gemeinsamer elterlicher Haushalt A12",120,.yes⟩

def residenceService : ServiceKey :=
  ⟨familyPair,household.household,household.household,"Dienstverzeichnis Tag 120—1",
    "Ava räumt den von ihr mitgenutzten Küchenarbeitstisch ab",120⟩

def dependency : RearingOrMaintenance := ⟨familyPair,household.household,120,.no,.yes⟩
def domestic : ServiceReview :=
  ⟨family,residenceService,household,dependency,.household household.household .yes,⟨residenceService,.yes,.yes⟩,none⟩

def smallBusiness : ServiceReview :=
  let key : ServiceKey := { residenceService with
    site := "Laden Rahim Sommer S23"
    id := "Zählhilfe am Ladentisch"
    service := "Kurze Inventurliste im zugeordneten Familiengeschäft abgleichen" }
  { domestic with
    key := key
    place := .business key.site .yes
    proportionality := ⟨key,.yes,.yes⟩
    dependency := {dependency with beingRaisedByTheParents := .yes, beingMaintainedByTheParents := .no} }

def performedDomestic : ServiceReview :=
  {domestic with performance := some ⟨residenceService,event "Geschuldeter Tischdienst geleistet" 121,.yes⟩}

def contributionKey : HouseholdContributionKey :=
  ⟨familyPair,household.household,"HH120-3","Eigene Zahlung für die Stromrechnung des gemeinsamen Haushalts"⟩

def legalDoubt : IntentReview := ⟨contributionKey,"Stromkostenüberweisung HH120-3",120,170,.doubtAfterInterpretation .yes⟩

def expense : HouseholdContribution :=
  ⟨family,contributionKey,household,event legalDoubt.eventName 120,.found 18,.paysExpense .yes,.yes,.yes,some legalDoubt⟩

def materials : HouseholdContribution :=
  let key : HouseholdContributionKey := {contributionKey with
    id := "HH120-4", item := "Eigener Materialvorrat zur Deckung des Haushaltsbedarfs"}
  let eventId := "Überlassung an Rahim HH120-4"
  {expense with
    key := key, event := event eventId 120, method := .handsOverToParent .yes,
    intent := some {legalDoubt with key := key, eventName := eventId}}

theorem the_direct_parentage_establishes_four_relational_duties :
    family.duties =
      [⟨familyPair.parent,familyPair.child,.assistance,120⟩,⟨familyPair.parent,familyPair.child,.consideration,120⟩,
       ⟨familyPair.child,familyPair.parent,.assistance,120⟩,⟨familyPair.child,familyPair.parent,.consideration,120⟩] ∧
    ({family with parentage := none}.duties).isEmpty = true ∧
    isOpen ({family with parentage := none}.parentOf assistanceSource) = true ∧
    ({family with parentage := some {parentage with directPath.steps := [⟨"Lena Sommer",.yes⟩,⟨familyPair.parent,.yes⟩]}}.parentOf assistanceSource).established false = true :=
  by decide +kernel

theorem household_and_business_duties_use_either_dependency_route_and_the_precise_bound_case :
    domestic.owed.established = true ∧
    smallBusiness.owed.established = true ∧
    ({domestic with dependency.beingMaintainedByTheParents := .no}.owed).established false = true ∧
    ({domestic with household.childBelongsToTheParentalHousehold := .no}.owed).established false = true ∧
    ({smallBusiness with place := .business "Fremdunternehmen" .yes}.owed).established false = true ∧
    isOpen ({domestic with dependency.beingMaintainedByTheParents := .unknown}.owed) = true := by decide +kernel

theorem suitability_for_strength_and_position_does_not_assert_actual_performance :
    isOpen ({domestic with proportionality.appropriateToThisChildsStrength := .unknown}.owed) = true ∧
    ({domestic with proportionality.appropriateToThisChildsPositionInLife := .no}.owed).established false = true ∧
    isOpen domestic.wasRendered = true ∧ performedDomestic.wasRendered.established = true := by decide +kernel

theorem adult_household_contributions_can_take_both_forms_and_require_the_childs_own_property :
    expense.qualifies.established = true ∧ materials.qualifies.established = true ∧
    expense.presumedNoReimbursementIntent.established = true ∧
    materials.presumedNoReimbursementIntent.established = true ∧
    ({expense with completedYears := .found 17}.qualifies).established false = true ∧
    ({expense with fromThisChildsOwnAssets := .no}.qualifies).established false = true ∧
    ({materials with specificallyToPayThisHouseholdsCosts := .no}.qualifies).established false = true ∧
    isOpen ({expense with completedYears := .unknown}.qualifies) = true := by decide +kernel

theorem established_remaining_doubt_is_separate_from_unreviewed_and_contrary_intent :
    ({expense with intent := none}.qualifies).established = true ∧
    isOpen ({expense with intent := none}.presumedNoReimbursementIntent) = true ∧
    isOpen ({expense with event.name := "Andere Buchung HH120-5"}.presumedNoReimbursementIntent) = true ∧
    ({expense with intent := some {legalDoubt with finding := .intendsRecovery .yes}}.presumedNoReimbursementIntent).established false = true ∧
    ({expense with intent := some {legalDoubt with finding := .lacksRecoveryIntent .yes}}.presumedNoReimbursementIntent).established false = true :=
  by decide +kernel

def row (id description : String) (results : List (Branch String)) (c : FamilyAt := family) : PackageCase :=
  ⟨"parent-child-" ++ id,description,results,some c.asOf,[],
    ["Rechtliche Elternstellung und Zugehörigkeit sind personenbezogen; weitere Familien-, Vertrags- und Erbrechtsfolgen haben gesonderte Voraussetzungen."]⟩

def cases : List PackageCase := [
  row "confirmed-direct-parentage" "Rahim und Ava haben ein bestätigtes unmittelbares Eltern-Kind-Verhältnis." family.dutyFindings,
  row "parentage-still-open" "Die rechtliche Elternstellung am maßgeblichen Zeitpunkt ist in der Fallakte nicht geklärt."
    {family with parentage := none}.dutyFindings,
  row "owed-household-service" "Das Kind lebt im Haushalt und erhält Unterhalt. Die konkrete angemessene Hausarbeit wurde tatsächlich geleistet." performedDomestic.findings,
  row "owed-business-service" "Das Kind wird im elterlichen Haushalt erzogen. Die bezeichnete zumutbare Tätigkeit gehört zum Geschäft des Elternteils; eine Leistung ist noch nicht belegt."
    smallBusiness.findings,
  row "nonmember" "Das Kind lebt nicht mehr im elterlichen Hausstand. Die häusliche Leistung ist ihm daher auf diesem Weg nicht geschuldet."
    {domestic with household.childBelongsToTheParentalHousehold := .no}.findings,
  row "child-overburdened" "Die konkret angefragte Tätigkeit ist aufgrund der Lebensstellung rechtlich nicht angemessen."
    {domestic with proportionality.appropriateToThisChildsPositionInLife := .no}.findings,
  row "child-strength-unknown" "Zugehörigkeit und Erziehung sind geklärt, aber die Kräfte des Kindes für diesen Dienst noch nicht."
    {smallBusiness with proportionality.appropriateToThisChildsStrength := .unknown}.findings,
  row "adult-child-pays-household-expense" "Ava ist am Zahlungstag gerade volljährig und zahlt aus eigenen Mitteln die gemeinsame Stromrechnung. Ein Ersatzwille bleibt nach Auslegung zweifelhaft." expense.findings,
  row "adult-child-contributes-own-property" "Ava überlässt dem Elternteil eigene Mittel zum Ersatz des Haushaltsvorrats. Die Auslegung eines Ersatzwunsches ist für genau diese Überlassung rechtlich nicht eindeutig."
    materials.findings,
  row "underage-household-expense" "Beim tatsächlichen Zahlungsvorgang war das Kind siebzehn. Die Auslegung des Ersatzwillens ist weiter eine eigene Frage."
    {expense with completedYears := .found 17}.findings,
  row "known-reimbursement-intent" "Die Auslegung ergibt, dass Ava bei der Aufwendung Ersatz verlangen wollte. Eine solche Feststellung verdrängt die Zweifelsregel."
    {expense with intent := some {legalDoubt with finding := .intendsRecovery .yes}}.findings,
  row "unreviewed-reimbursement-intent" "Die nach § 1620 einschlägige Leistung ist belegt; der damalige Ersatzwille wurde noch nicht geprüft."
    {expense with intent := none}.findings,
  row "foreign-funds" "Die identifizierte Zahlung stammt ausdrücklich aus fremdem Vermögen."
    {expense with fromThisChildsOwnAssets := .no}.findings]

def package : Package := ⟨"parent-child-household","Beistand, Rücksicht und Haushaltsleistungen zwischen Eltern und Kindern",cases⟩
end GermanLegalLean.BGB.ChildFamilyObligationsCases
