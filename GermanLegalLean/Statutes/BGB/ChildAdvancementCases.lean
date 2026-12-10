import GermanLegalLean.Statutes.BGB.ChildAdvancementDefects

namespace GermanLegalLean.BGB.ChildAdvancementCases

open ChildAdvancementFunding ChildAdvancementDefects
open ChildFamilyObligations (Pair ParentageAt)
open AvoidanceGrounds (Moment Observation)
open Std.Time

def when (day : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2026 11 day, 0⟩
def act (id : String) (day : Day.Ordinal) : Act := ⟨id,.occurred (when day)⟩
def isOpen (g : Guard) : Bool := !g.established && !g.established false
def isDisputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def pair : Pair := ⟨"Selim Berger","Noa Berger"⟩
def key : AdvanceKey := ⟨"Werkstatt-Ausstattung B6",pair,"Großformatdrucker G10","Grundgerät ohne Folgeverträge"⟩

def familyLink (p : Pair) (t : Moment) : ParentageAt :=
  ⟨p,t.tick?.getD 0,⟨p.child,[⟨p.parent,.yes⟩]⟩⟩

def fatherAdvance : Advance :=
  ⟨key,when 30,"Übertragung des G10",.occurred (when 19),.conferred .yes,.yes,.father,some (familyLink pair (when 19)),
    .independentPosition,.establishEconomicSituation,.yes,.no⟩

def binding (a : Advance) : AdvanceBinding := ⟨a.key,a.eventId,a.occurred.when?.getD (when 1)⟩

def parentalFunds (a : Advance) : OwnershipReview :=
  ⟨a,some ⟨binding a,.documented .parentsOwn .yes⟩,none⟩

def appraisal : Appraisal := ⟨binding fatherAdvance,⟨780000,.euro⟩,⟨500000,.euro⟩,.yes,.yes⟩

def excessive : Review := ⟨parentalFunds fatherAdvance,some appraisal⟩

def proportionate : Review :=
  {excessive with appraisal := some {appraisal with deliveredValue.cents := 440000}}

def maternalPair : Pair := ⟨"Lina Bove","Ira Bove"⟩
def motherAdvance : Advance := {
  fatherAdvance with
  key := ⟨"Instandsetzung Werkbank B20",maternalPair,"Erste Werkbank für die eigene Tätigkeit","Werkbankposition B20-1"⟩
  eventId := "Überlassung Werkbank B20"
  role := .mother
  parentage := some (familyLink maternalPair (when 19))
  occasion := .marriage
  aim := .maintainPositionInLife
}

def doubt (a : Advance) : OriginReview := ⟨binding a,.remainingDoubt .yes⟩

def parentalManagement : Management :=
  ⟨binding fatherAdvance,"Anlagekonto des Kindes H6",.parentalCustody (.found 16) (.reviewedUnexcluded .yes),.yes⟩

def fatherDoubt : OwnershipReview := ⟨fatherAdvance,some (doubt fatherAdvance),some parentalManagement⟩

def motherDoubt : OwnershipReview :=
  ⟨motherAdvance,some (doubt motherAdvance),some
    ⟨binding motherAdvance,"Klärungsbedürftiger Fonds Ira Bove",
      .guardianship "Wirksame wirtschaftliche Vermögensvormundschaft B20" .yes,.yes⟩⟩

def authorityMatter : AdultCareDutiesAndWishes.Matter :=
  let atTime := (when 19).tick?.getD 100000
  let ctx : AdultCareAppointment.CaseRef := ⟨"AG Köln-Betreuung B104",pair.child,atTime⟩
  let court := "AG Köln"
  let instrument := "Beschluss B104 zur Einsetzung in die Vermögenssorge"
  let area : AdultCareAppointment.Area := .ordinary "Genau begrenzte Verwaltungsbefugnis über die liquide Reserve"
  let event := fun eventId (t : Tick) receiver =>
    ({docket := ctx.docket,person := ctx.person,eventId := eventId,actor := court,recipient := receiver,
       subject := instrument,event := ⟨.yes,some t⟩,qualified := .yes} : AdultCareAppointment.CaseEvent)
  let issued := event "Wirksamer Bestellungsakt K22" (atTime - 4000) pair.child
  let recorded := event "Bekanntgabe an Selim K27" (atTime - 3000) pair.parent
  let order : AdultCareAppointment.CourtOrder := ⟨ctx,court,instrument,pair.parent,issued,.yes,.ordinary recorded⟩
  let age : AdultCareAppointment.Scope.AgeAtOrder :=
    ⟨{ctx with asOf := atTime - 4000},court,instrument,issued.eventId,some 35,.yes⟩
  ⟨⟨order,[⟨area,.yes,.unknown⟩],.yes,.ordinary age,.yes⟩,area,"Teilreserve C4 im Kindesvermögen",pair.parent,.yes⟩

def adultManagement : Management :=
  ⟨binding fatherAdvance,authorityMatter.question,.adultCare authorityMatter .yes,.yes⟩

def adultCareDoubt : OwnershipReview := {fatherDoubt with management := some adultManagement}

def dependsOnlyOnPostOffice : AdultCareDutiesAndWishes.Matter := {
  authorityMatter with
  area := .express .post
  office.assignments := [⟨.express .post,.yes,.yes⟩]
}

def unsupportedPostManagement : Management :=
  {adultManagement with kind := .adultCare dependsOnlyOnPostOffice .yes}

def exclusionFromFathersManagement : CareAdministration.AdministrationFacts := {
  identifiedChildAcquired := .yes
  originalAcquisition := .succession
  originOfDirections := .testament
  dispositionsLegallyApply := .yes
  exclusion := .one .father
  assetLink := .original
  otherParentHoldsCareForThisAsset := .yes
}

def exclusionRecord : CustodyExclusion :=
  .boundExclusion (binding fatherAdvance) parentalManagement.managedAssets exclusionFromFathersManagement

def conflictingManagement : Management :=
  {parentalManagement with kind := .parentalCustody (.found 16) exclusionRecord}

def excluded : OwnershipReview :=
  {fatherDoubt with management := some conflictingManagement}

theorem exact_parental_advancement_split_uses_the_attested_transfer_value_and_appropriate_limit :
    (excessive.giftExcess == some ⟨280000,.euro⟩) = true ∧
    (excessive.withinAppropriateLimit == some ⟨500000,.euro⟩) = true ∧
    (proportionate.giftExcess == some ⟨0,.euro⟩) = true ∧
    (proportionate.withinAppropriateLimit == some ⟨440000,.euro⟩) = true ∧
    excessive.alsoWithoutPriorDuty.established = true ∧
    ({excessive with ownership.advance.earlierLegalDutyToGrant := .yes}.giftExcess == some ⟨280000,.euro⟩) = true := by
  decide +kernel

theorem statutory_occasion_and_purpose_cannot_be_replaced_by_an_unrelated_gift :
    (motherAdvance.qualifies qualificationSource).established = true ∧
    ({motherAdvance with occasion := .civilPartnership}.qualifies qualificationSource).established = true ∧
    ({fatherAdvance with occasion := .other}.qualifies qualificationSource).established false = true ∧
    ({fatherAdvance with aim := .other}.qualifies qualificationSource).established false = true ∧
    isOpen ({excessive with appraisal := some {appraisal with binding.key.portion := "Fremde Position"}}.giftSplit) = true ∧
    ({excessive with appraisal := some {appraisal with appropriateLimit.currency := .foreign "CHF"}}.giftExcess).isNone = true := by decide +kernel

theorem origins_are_presumed_for_the_exact_managing_parent_with_appropriately_remaining_doubt :
    (fatherDoubt.presumedChildFunding .father).established = true ∧
    (motherDoubt.presumedChildFunding .mother).established = true ∧
    (motherDoubt.presumedChildFunding .father).established false = true ∧
    (adultCareDoubt.presumedChildFunding .father).established = true ∧
    isDisputed ({adultCareDoubt with management := some unsupportedPostManagement}.presumedChildFunding .father) = true ∧
    ((parentalFunds fatherAdvance).presumedChildFunding .father).established false = true ∧
    isOpen ({fatherDoubt with origin := none}.presumedChildFunding .father) = true ∧
    isDisputed (excluded.presumedChildFunding .father) = true ∧
    ({excessive with ownership := adultCareDoubt}.giftExcess).isNone = true := by decide +kernel

def warranty : WarrantyReview := ⟨proportionate.ownership,.unknown⟩

def defectKey : DefectKey := ⟨key,"Nicht übernommenes Recht eines Dritten am Werkstattdrucker",.legal⟩
def legalDefect : Defect :=
  ⟨binding fatherAdvance,defectKey,.occurred (when 16),.unassumedRight "Leasinggeber F1" .yes .no,.yes⟩
def hiddenLegal : Concealment :=
  ⟨defectKey,act "Verschweigen der Fremdzuordnung bei Übergabe" 19,.yes⟩
def legalLoss : Loss :=
  ⟨defectKey,.concealment,act "Konkrete nachgewiesene Mehrkosten durch Entzug des Gegenstands" 26,.yes⟩

def physicallyDefective : Defect :=
  ⟨binding fatherAdvance,⟨key,"Schwere Störung der Druckwalze",.physical⟩,.occurred (when 19),.reviewed .yes,.yes⟩
def hiddenPhysical : Concealment :=
  ⟨physicallyDefective.key,act "Gebundenes arglistiges Verschweigen am Übergabetag" 19,.yes⟩
def physicalLoss : Loss :=
  ⟨physicallyDefective.key,.concealment,act "Kausal bestätigte Zusatzkosten für ausgeschlossene Aufträge" 24,.yes⟩

def acquisition : Acquisition :=
  ⟨binding fatherAdvance,act "Verbindliches Ausstattungsversprechen vom 10.11." 10,.yes,.yes,
    act "Ausstattender erwirbt den zugesagten Gegenstand" 16,.yes,.generic⟩

def legalKnowledge : Knowledge :=
  ⟨defectKey,acquisition.acquired.id,when 16,.no,.yes⟩

def physicalKnowledge : Knowledge :=
  ⟨physicallyDefective.key,acquisition.acquired.id,when 16,.yes,.no⟩

def delivery : Delivery := ⟨binding fatherAdvance,act fatherAdvance.eventId 19,.yes⟩
def nonperformanceLegal : Loss := {legalLoss with kind := .nonperformance}
def nonperformancePhysical : Loss := {physicalLoss with kind := .nonperformance}

def legalRules : LegalSaleRule := ⟨binding fatherAdvance,.section435,.yes⟩
def physicalRules : PhysicalSaleRule := ⟨physicallyDefective.key,when 30,.limitation438,.replacement,.yes⟩

theorem appropriate_nongift_advancement_still_has_precisely_bound_defect_liability :
    (proportionate.giftExcess == some ⟨0,.euro⟩) = true ∧ warranty.applies.established = true ∧
    (concealmentDamages warranty legalDefect hiddenLegal legalLoss .legal).established = true ∧
    (concealmentDamages warranty physicallyDefective hiddenPhysical physicalLoss .physical).established = true ∧
    (concealmentDamages warranty physicallyDefective {hiddenPhysical with exactlyThisDefectWasFraudulentlyKeptFromChild := .no}
      physicalLoss .physical).established false = true ∧
    isOpen (concealmentDamages warranty legalDefect hiddenLegal {legalLoss with defect.advance.portion := "Fremde Position"} .legal) = true :=
  by decide +kernel

theorem later_acquisition_has_distinct_title_and_generic_thing_remedies :
    (laterLegalDamages warranty acquisition legalDefect legalKnowledge nonperformanceLegal).established = true ∧
    (replacementClaim warranty physicallyDefective acquisition physicalKnowledge delivery).established = true ∧
    (damagesInPlaceOfReplacement warranty physicallyDefective acquisition physicalKnowledge delivery hiddenPhysical nonperformancePhysical).established = true ∧
    (replacementClaim warranty physicallyDefective {acquisition with specificationAtPromise := .individual}
      physicalKnowledge delivery).established false = true ∧
    isDisputed (laterLegalDamages warranty {acquisition with promise.id := acquisition.acquired.id}
      legalDefect legalKnowledge nonperformanceLegal) = true ∧
    isOpen (replacementClaim warranty physicallyDefective acquisition {physicalKnowledge with testedAt := when 19} delivery) = true :=
  by decide +kernel

theorem correspondence_cannot_load_a_sale_price_into_the_advancement :
    (legalRules.applies warranty acquisition).established = true ∧
    ({legalRules with target := .priceAndAcceptance433Two}.applies warranty acquisition).established false = true ∧
    (physicalRules.applies warranty physicallyDefective acquisition physicalKnowledge delivery hiddenPhysical nonperformancePhysical).established = true ∧
    ({physicalRules with target := .priceAndAcceptance433Two}.applies warranty physicallyDefective
      acquisition physicalKnowledge delivery hiddenPhysical nonperformancePhysical).established false = true := by decide +kernel

def row (id description : String) (a : Advance) (results : List (Branch String)) : PackageCase :=
  ⟨"child-advancement-" ++ id,description,results,a.asOf.tick?,[],
    ["Angemessenheit, relevanter Anlass und Zweck sowie Rechtsmacht bleiben konkret benannte Voraussetzungen. Etwaige formelle Wirksamkeit und erbrechtliche Gesamtfolgen sind gesonderte Fragen."]⟩

def fundingRow (id description : String) (r : Review) : PackageCase :=
  row id description r.ownership.advance r.findings

def warrantyRow (id description : String) (r : WarrantyReview) (specific : Branch String) : PackageCase :=
  row id description r.advance [basisFinding r,specific]

def cases : List PackageCase := [
  fundingRow "qualified-partial-excess" "Selim unterstützt Noas selbständige wirtschaftliche Stellung ohne vorherige Pflicht. Die Ausstattung ist 7.800 Euro wert. Die individuell ermittelte Angemessenheitsgrenze beträgt 5.000 Euro." excessive,
  fundingRow "fully-within-appropriate-limit" "Der bestätigte Ausstattungswert von 4.400 Euro ist in diesem Fall insgesamt angemessen." proportionate,
  fundingRow "another-concrete-purpose" "Die überprüfte Zuwendung verfolgt einen anderen Zweck als Begründung oder Erhaltung der Wirtschaft oder Lebensstellung."
    {excessive with ownership.advance.aim := .other},
  fundingRow "different-currencies" "Der Wert ist in Euro, die Angemessenheitsgrenze in einer unverbundenen CHF-Beurteilung angegeben."
    {excessive with appraisal := some {appraisal with appropriateLimit.currency := .foreign "CHF"}},
  fundingRow "father-while-managing-under-custody" "Der Vater verwaltet das genau bezeichnete Kindesvermögen kraft Vermögenssorge. Nach konkreter Prüfung bleibt die Herkunft der gewährten Ausstattung ungeklärt."
    ⟨fatherDoubt,none⟩,
  fundingRow "mother-while-managing-under-guardianship" "Die Mutter verwaltet die Fondsposition in einer bestätigten Vormundschaft. Nach Herkunftsprüfung verbleibt ein echter Zweifel."
    ⟨motherDoubt,none⟩,
  fundingRow "father-while-managing-under-adult-care" "Der Vater verwaltet das genau zugeordnete Vermögen seines volljährigen Kindes aufgrund aktiver gerichtlich bestellter Betreuung. Die Mittelherkunft aus diesem oder seinem Vermögen ist zweifelhaft."
    ⟨adultCareDoubt,none⟩,
  fundingRow "postal-appointment-does-not-administer-child-assets"
    "Dieselbe konkrete Betreuungsurkunde weist nur die Postangelegenheit aus. Die zugleich behauptete Vermögensverwaltung ist damit im geprüften Ausschnitt streitig."
    ⟨{adultCareDoubt with management := some unsupportedPostManagement},none⟩,
  fundingRow "inheritance-exclusion-contradicts-custody" "Für das gleiche Vermögen steht die rechtliche Verwaltungszuordnung zum Vater neben einer belegten ihn ausschließenden testamentarischen Verfügung."
    ⟨excluded,none⟩,
  fundingRow "origin-not-investigated" "Die zuständige elterliche Verwaltung ist belegt. Eine Untersuchung der Finanzierungsquelle fehlt."
    ⟨{fatherDoubt with origin := none},none⟩,
  warrantyRow "nongift-hidden-legal-defect" "Die angemessene, daher als Schenkung mit null bewertete Ausstattung verursacht durch den arglistig verschwiegenen Rechtsmangel einen festgestellten Schaden."
    warranty (concealmentFinding warranty legalDefect hiddenLegal legalLoss .legal),
  warrantyRow "nongift-hidden-physical-defect" "Der Schenkermaßstab gilt auch für die angemessene Ausstattung. Der rechtsrelevante Fehler wurde konkret verschwiegen und verursachte einen Schaden."
    warranty (concealmentFinding warranty physicallyDefective hiddenPhysical physicalLoss .physical),
  warrantyRow "lawful-disclosure-no-claim-on-this-basis" "Für den Sachmangel steht fest, dass er bei der konkreten Ausstattung nicht arglistig verschwiegen wurde."
    warranty (concealmentFinding warranty physicallyDefective {hiddenPhysical with exactlyThisDefectWasFraudulentlyKeptFromChild := .no}
      physicalLoss .physical),
  warrantyRow "legal-defect-in-later-acquired-thing" "Nach dem vorausgegangenen verbindlichen Versprechen erwirbt Selim den Gegenstand. Bei Erwerb blieb ihm der Rechtsmangel grob fahrlässig unbekannt."
    warranty (legalDamagesFinding warranty legalDefect acquisition legalKnowledge nonperformanceLegal),
  warrantyRow "later-generic-delivery-with-defect" "Selim verspricht einen nur der Gattung nach bestimmten Drucker, erwirbt später das konkret gelieferte Gerät und kennt den Sachmangel."
    warranty (replacementFinding warranty physicallyDefective acquisition physicalKnowledge delivery),
  warrantyRow "later-individual-delivery-no-generic-replacement" "Die Sache war bereits beim Versprechen individuell bestimmt. Der geprüfte besondere Gattungsanspruch greift deshalb nicht."
    warranty (replacementFinding warranty physicallyDefective {acquisition with specificationAtPromise := .individual} physicalKnowledge delivery),
  warrantyRow "damages-instead-of-generic-replacement" "Beim Gattungsweg ist der Fehler außerdem arglistig verschwiegen. Ein kausal entstandener Schaden ist belegt."
    warranty (alternateFinding warranty physicallyDefective acquisition physicalKnowledge delivery hiddenPhysical nonperformancePhysical),
  warrantyRow "legal-defect-corresponding-purchase-rule" "Die genau bestimmte Rechtsmängelvorschrift des Kaufrechts ist für den konkreten Anschluss geprüft."
    warranty (legalSaleFinding warranty acquisition legalRules),
  warrantyRow "physical-defect-corresponding-purchase-rule" "Die Kaufgewährleistungsregel ist entsprechend auf den konkret belegten Sachmangelanspruch des Kindes geprüft."
    warranty (physicalSaleFinding warranty physicallyDefective acquisition physicalKnowledge delivery hiddenPhysical nonperformancePhysical physicalRules)
]

def package : Package := ⟨"child-advancement","Ausstattung aus Eltern- und Kindesvermögen, Umfang der Schenkung und Gewährleistung",cases⟩
end GermanLegalLean.BGB.ChildAdvancementCases
