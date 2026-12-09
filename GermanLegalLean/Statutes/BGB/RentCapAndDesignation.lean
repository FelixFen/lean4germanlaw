import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.RentCapAndDesignation

open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)

abbrev rentSource := "bgb.556d.1.1.initial-rent-cap"
abbrev authoritySource := "bgb.556d.2.1.designation-by-state-government"
abbrev marketSource := "bgb.556d.2.2.particularly-endangered-rental-supply"
abbrev indicationsSource := "bgb.556d.2.3.nonexhaustive-indications"
abbrev fasterIncreaseSource := "bgb.556d.2.3.1.rents-rise-faster"
abbrev higherBurdenSource := "bgb.556d.2.3.2.higher-household-rent-burden"
abbrev growthSource := "bgb.556d.2.3.3.population-growth-without-required-housing"
abbrev vacancySource := "bgb.556d.2.3.4.low-vacancy-with-high-demand"
abbrev sunsetSource := "bgb.556d.2.4.expiry-by-end-of-2029"
abbrev reasonsSource := "bgb.556d.2.5.reasons-required"
abbrev localFactsSource := "bgb.556d.2.6.reasons-for-particular-area"
abbrev remedySource := "bgb.556d.2.7.reasons-specify-planned-remedies"

private def claim (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def result (id text subject : String) (sources : List String) (guard : Guard)
    (effect : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,text,guard,if guard.established then effect else none⟩

inductive Land where
  | badenWuerttemberg | bayern | berlin | brandenburg | bremen | hamburg | hessen
  | mecklenburgVorpommern | niedersachsen | nordrheinWestfalen | rheinlandPfalz | saarland
  | sachsen | sachsenAnhalt | schleswigHolstein | thueringen
  deriving BEq, Repr

structure Area where
  land : Land
  municipality : String
  identifiedPart : Option String := none
  deriving BEq, Repr

def Area.label (a : Area) : String := a.municipality ++ (a.identifiedPart.map (" · " ++ ·)).getD ""

def Area.identified (a : Area) : Bool :=
  !a.municipality.isEmpty && (a.identifiedPart.map (!·.isEmpty)).getD true

def firstDayOfAmendedEnablingAct : Deadlines.Date := Std.Time.PlainDate.ofYearMonthDayClip 2025 7 23

def firstDayBeyondSunset : Deadlines.Date := Std.Time.PlainDate.ofYearMonthDayClip 2030 1 1

inductive RegulationEnd where
  | firstDayExcluded (day : Deadlines.Date)
  | definitelyContinuesWithoutEnd
  | unknown | disputed
  deriving Repr

def RegulationEnd.meetsSunset (expiry : RegulationEnd) : Guard :=
  match expiry with
  | .firstDayExcluded day => .check "Rechtlich bestimmtes Ende liegt spätestens beim Beginn des 1. Januar 2030"
      (compare day firstDayBeyondSunset).isLE
  | .definitelyContinuesWithoutEnd => .bottom
  | .unknown => claim sunsetSource "Rechtlich maßgebliches Außerkrafttreten der bezeichneten Verordnung" .unknown
  | .disputed => claim sunsetSource "Zeitpunkt des Außerkrafttretens ist streitig" .disputed

inductive RegulatoryContent where
  | areaDesignation
  | declaresDifferentInitialRentCap
  | other (description : String) (isDesignationOfSpecifiedArea : Evidence)
  deriving Repr

def RegulatoryContent.designates : RegulatoryContent → Guard
  | .areaDesignation => .top
  | .declaresDifferentInitialRentCap => .bottom
  | .other text evidence => .all [.check "Geprüfter Verordnungszweig ist bezeichnet" !text.isEmpty,
      claim authoritySource "Die bezeichnete Regelung ist sachlich eine Gebietsausweisung" evidence]

structure Designation where
  id : String
  area : Area
  issuingLand : Land
  examined : Observation
  asOf : Moment
  startsOn : Datum Deadlines.Date := .unknown
  expiry : RegulationEnd := .unknown
  content : RegulatoryContent
  applicableEnablingAct : Evidence := .unknown
  justifiedByThisProvision : Evidence := .unknown
  isActOfStateGovernment : Evidence := .unknown
  isRegulation : Evidence := .unknown
  deriving Repr

def Designation.scope (x : Designation) (src : String) : Guard := .all [
  .check "Geprüfte Verordnungsfassung und Gebiet sind bezeichnet" (!x.id.isEmpty && x.area.identified),
  x.examined.seen x.asOf "Maßgeblicher Erlasszeitpunkt der untersuchten Verordnungsfassung" [src],
  match x.examined.when? with
  | some atTime => .check "Geprüfter Erlass beruht auf der seit dem 23. Juli 2025 geltenden Ermächtigung"
      (compare firstDayOfAmendedEnablingAct atTime.day).isLE
  | none => claim src "Zeitlich einschlägige Fassung der Ermächtigung" .unknown,
  claim src "Gepinnte Fassung des § 556d Abs. 2 ist für den untersuchten Vorgang anwendbar" x.applicableEnablingAct,
  claim src "Der bezeichnete Regelungszweig stützt sich auf diese Ermächtigung" x.justifiedByThisProvision]

def Designation.mandate (x : Designation) : Guard := .all [x.scope authoritySource,
  .check "Erlassendes Land und rechtlich erfasstes Gebiet sind einander zugeordnet" (x.issuingLand == x.area.land),
  claim authoritySource "Die zuständige Landesregierung hat den bezeichneten Zweig erlassen" x.isActOfStateGovernment,
  claim authoritySource "Der geprüfte Erlass ist eine Rechtsverordnung" x.isRegulation,x.content.designates]

def Designation.activeOn (x : Designation) (atTime : Moment) : Guard := .all [
  .check "Die Verordnungsakte reicht bis zum geprüften Anwendungszeitpunkt" (atTime.noLaterThan x.asOf),
  x.examined.seen atTime "Erlass der bezeichneten Verordnungsfassung bis zum maßgeblichen Zeitpunkt" [authoritySource],
  x.startsOn.checked "Erster rechtlich maßgeblicher Anwendungszeitpunkt" [authoritySource]
    (fun day => .check "Die bezeichnete Verordnung galt beim Vertragsschluss bereits" (compare day atTime.day).isLE),
  match x.expiry with
  | .firstDayExcluded day => .check "Vertragsschluss lag vor dem ersten Tag außerhalb der Verordnungsdauer"
      (compare atTime.day day).isLT
  | .definitelyContinuesWithoutEnd => .top
  | .unknown => claim sunsetSource "Rechtlicher Bestand der Verordnung zu diesem Zeitpunkt" .unknown
  | .disputed => claim sunsetSource "Rechtlicher Bestand der Verordnung zu diesem Zeitpunkt ist streitig" .disputed]

structure MarketReview where
  area : Area
  enoughRentalHousingAtReasonableConditionsEspeciallyEndangered : Evidence := .unknown
  rentsClearlyOutpaceNationalTrend : Evidence := .unknown
  householdRentBurdenClearlyExceedsNationalAverage : Evidence := .unknown
  populationGrowing : Evidence := .unknown
  necessaryAdditionalHousingNotBuilt : Evidence := .unknown
  vacancyLow : Evidence := .unknown
  demandHigh : Evidence := .unknown
  deriving Repr

def MarketReview.applies (m : MarketReview) (x : Designation) : Guard :=
  .all [.check "Bewertung der Wohnungsversorgung betrifft genau das ausgewiesene Gebiet" (m.area == x.area),
    claim marketSource "Die ausreichende Versorgung mit Mietwohnungen zu angemessenen Bedingungen ist dort nach rechtlicher Bewertung besonders gefährdet"
      m.enoughRentalHousingAtReasonableConditionsEspeciallyEndangered]

def MarketReview.indications (m : MarketReview) (x : Designation) : List (Branch String) :=
  let common := Guard.all [x.scope marketSource,
    .check "Die Daten betreffen genau die betrachtete Gebietsausweisung" (m.area == x.area)]
  let possibilities := [
    (fasterIncreaseSource,"556d-indicator-rent-increase","Ein deutlich stärkerer Mietanstieg als im Bundesdurchschnitt ist belegt.",
      claim fasterIncreaseSource "Deutlich stärkerer Anstieg der Mieten" m.rentsClearlyOutpaceNationalTrend),
    (higherBurdenSource,"556d-indicator-household-burden","Eine deutlich überdurchschnittliche Mietbelastung der Haushalte ist belegt.",
      claim higherBurdenSource "Deutlich höhere durchschnittliche Mietbelastung der Haushalte" m.householdRentBurdenClearlyExceedsNationalAverage),
    (growthSource,"556d-indicator-unmet-growth","Wohnbevölkerung wächst ohne den dafür erforderlichen Neubau.",
      Guard.all [claim growthSource "Wachsende Wohnbevölkerung" m.populationGrowing,
        claim growthSource "Fehlender erforderlicher Wohnungsneubau" m.necessaryAdditionalHousingNotBuilt]),
    (vacancySource,"556d-indicator-inadequate-vacancy","Bei großer Nachfrage ist geringer Leerstand belegt.",
      Guard.all [claim vacancySource "Geringer Leerstand" m.vacancyLow, claim vacancySource "Große Nachfrage" m.demandHigh])]
  possibilities.map fun (src,id,description,guard) =>
    result id description x.area.label [indicationsSource,src] (.all [common,guard])

structure Reasoning where
  namesDesignation : String
  coversArea : Area
  reasonedInRequiredManner : Evidence := .unknown
  identifiesFactsEstablishingThisMarketCondition : Evidence := .unknown
  specifiesRemedialMeasuresForAreaAndRegulationPeriod : Evidence := .unknown
  deriving Repr

def Reasoning.common (r : Reasoning) (x : Designation) (src : String) : Guard := .all [
  x.scope src,
  .check "Die tatsächlich geprüfte Begründung gehört zu dieser Verordnungsfassung und Gebietsausweisung"
    (r.namesDesignation == x.id && r.coversArea == x.area)]

def Reasoning.reasoned (r : Reasoning) (x : Designation) : Guard :=
  .all [r.common x reasonsSource,claim reasonsSource "Die vorgeschriebene Begründung liegt für diese Ausweisung vor" r.reasonedInRequiredManner]

def Reasoning.localFacts (r : Reasoning) (x : Designation) : Guard := .all [r.reasoned x,
  claim localFactsSource "Begründung bezeichnet die tatsächlichen Grundlagen des angespannten Wohnungsmarkts im geprüften Einzelfall"
    r.identifiesFactsEstablishingThisMarketCondition]

def Reasoning.measures (r : Reasoning) (x : Designation) : Guard := .all [r.reasoned x,
  claim remedySource "Begründung nennt geplante Abhilfemaßnahmen für das ausgewiesene Gebiet und den maßgeblichen Zeitraum"
    r.specifiesRemedialMeasuresForAreaAndRegulationPeriod]

structure RegulationReview where
  designation : Designation
  market : MarketReview
  reasoning : Reasoning
  otherEnactmentRequirementsForThisDesignation : Evidence := .unknown
  deriving Repr

def RegulationReview.covered (f : RegulationReview) : Guard :=
  let x := f.designation
  .all [x.mandate,f.market.applies x,x.expiry.meetsSunset,f.reasoning.localFacts x,f.reasoning.measures x]

def RegulationReview.findings (f : RegulationReview) : List (Branch String) :=
  let x := f.designation
  let subject := x.id ++ " · " ++ x.area.label
  [ result "556d-content-within-enabling-act" "Der bezeichnete Regelungszweig hat die Form und die sachliche Reichweite einer Gebietsausweisung der zuständigen Landesregierung." subject
      [authoritySource] x.mandate,
    result "556d-content-outside-this-enabling-act" "Der konkret geprüfte Regelungszweig geht über die nach dieser Vorschrift ermächtigte Gebietsausweisung hinaus." subject
      [authoritySource] (.all [x.scope authoritySource,.deny x.content.designates]),
    result "556d-particular-risk-to-rental-market-supply" "Die besondere Gefährdung der Wohnungsversorgung ist für genau dieses Gebiet festgestellt." subject
      [marketSource] (.all [x.scope marketSource,f.market.applies x]),
    result "556d-sunset-met" "Das festgestellte Ende liegt spätestens beim gesetzlich vorgegebenen Außerkrafttreten mit Ablauf des 31. Dezember 2029." subject
      [sunsetSource] (.all [x.scope sunsetSource,x.expiry.meetsSunset]),
    result "556d-sunset-exceeded" "Der geltend gemachte Zeitraum überschreitet die Grenze der genannten Ermächtigung." subject
      [sunsetSource] (.all [x.scope sunsetSource,.deny x.expiry.meetsSunset]),
    result "556d-existing-reasons" "Die nach § 556d Abs. 2 verlangte Begründung ist der Gebietsausweisung zugeordnet." subject
      [reasonsSource] (f.reasoning.reasoned x),
    result "556d-reasons-show-particular-local-facts" "Die Begründung weist aus, auf welche örtlichen Tatsachen die Einordnung gestützt wird." subject
      [localFactsSource] (f.reasoning.localFacts x),
    result "556d-reasons-specify-remedies-for-area-and-period" "Die Begründung weist aus, welche Abhilfemaßnahmen die Landesregierung für das Gebiet und die Verordnungsdauer plant." subject
      [remedySource] (f.reasoning.measures x),
    result "556d-designation-covered-under-examined-requirements" "Die geprüften Anforderungen der bundesgesetzlichen Ermächtigung decken diese Gebietsausweisung." subject
      [authoritySource,marketSource,sunsetSource,reasonsSource,localFactsSource,remedySource] f.covered] ++
    f.market.indications x

structure InitialRentCase where
  agreement : String
  property : String
  area : Area
  conclusion : Observation
  asOf : Moment
  forResidentialSpace : Evidence := .unknown
  legallyLocatedInTheDesignatedArea : Evidence := .unknown
  evaluatedInitialRentBearsOnThisContract : Evidence := .unknown
  noSpecialRuleChangingThisCap : Evidence := .unknown
  comparableRentMonthlyCents : Datum Nat := .unknown
  initialRentMonthlyCents : Datum Nat := .unknown
  rentAmountsLegallyComparableUnder558Two : Evidence := .unknown
  deriving Repr

def InitialRentCase.scope (c : InitialRentCase) (f : RegulationReview) : Guard := .all [
  .check "Geprüfter Vertrag, Wohnung und Gebiet sind zugeordnet"
    (!c.agreement.isEmpty && !c.property.isEmpty && c.area == f.designation.area),
  c.conclusion.seen c.asOf "Abschluss des Wohnraummietvertrags" [rentSource],
  match c.conclusion.when? with
  | some atTime => f.designation.activeOn atTime
  | none => claim rentSource "Einschlägiger zeitlicher Bezug des Vertragsschlusses" .unknown,
  f.covered,
  claim rentSource "Weitere Wirksamkeits- und Anwendungsfragen der Rechtsverordnung sind für diese Wohnung geprüft" f.otherEnactmentRequirementsForThisDesignation,
  claim rentSource "Der konkrete Vertrag betrifft Wohnraum" c.forResidentialSpace,
  claim rentSource "Die konkrete Wohnung liegt im ausgewiesenen Gebiet" c.legallyLocatedInTheDesignatedArea,
  claim rentSource "Die bezeichnete Anfangsmiete gehört zu diesem Vertragsabschluss" c.evaluatedInitialRentBearsOnThisContract,
  claim rentSource "Für diesen Fall greifen keine abweichenden zeitlichen oder besonderen mietrechtlichen Regeln zur Grenzberechnung"
    c.noSpecialRuleChangingThisCap]

def InitialRentCase.compareToCap (c : InitialRentCase) (askAbove : Bool) : Guard := .all [
  claim rentSource "Anfangsmiete und ortsübliche Vergleichsmiete nach § 558 Abs. 2 sind bezogen auf genau diese Wohnung sachlich und zeitlich vergleichbar"
    c.rentAmountsLegallyComparableUnder558Two,
  c.comparableRentMonthlyCents.checked "Ortsübliche monatliche Vergleichsmiete in Eurocent" [rentSource] (fun reference =>
    .all [.check "Ortsübliche Vergleichsmiete ist positiv" (reference > 0),
      c.initialRentMonthlyCents.checked "Monatliche Anfangsmiete in Eurocent" [rentSource] (fun initial =>
        .check (if askAbove then s!"{initial} Cent Anfangsmiete übersteigen 110 Prozent der Vergleichsmiete von {reference} Cent"
          else s!"{initial} Cent Anfangsmiete liegen bei höchstens 110 Prozent der Vergleichsmiete von {reference} Cent")
          (decide (110 * reference < 100 * initial) == askAbove))])]

def InitialRentCase.findings (c : InitialRentCase) (f : RegulationReview) : List (Branch String) :=
  let subject := c.agreement ++ " · " ++ c.property
  [result "556d-initial-rent-above-applicable-cap" "Die vereinbarte Anfangsmiete überschreitet die nach § 556d bestimmte Grenze für den geprüften Fall." subject [rentSource]
      (.all [c.scope f,c.compareToCap true]) (c.conclusion.when?.bind Moment.tick?),
   result "556d-initial-rent-at-or-below-applicable-cap" "Die vereinbarte Anfangsmiete liegt auf oder unter der nach § 556d bestimmten Grenze." subject [rentSource]
      (.all [c.scope f,c.compareToCap false]) (c.conclusion.when?.bind Moment.tick?)]

namespace Examples

private def date (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : Deadlines.Date := Std.Time.PlainDate.ofYearMonthDayClip year month day

private def event (day : Deadlines.Date) : Observation := .occurred ⟨day,0⟩
private def area : Area := ⟨.hessen,"Fiktive Gemeinde Bergstadt",some "Innenstadt"⟩
private def designation : Designation where
  id := "Fiktive Gebietsverordnung RV"
  area := area
  issuingLand := .hessen
  examined := event (date 2026 3 1)
  asOf := ⟨date 2030 2 1,0⟩
  startsOn := .found (date 2026 4 1)
  expiry := .firstDayExcluded firstDayBeyondSunset
  content := .areaDesignation
  applicableEnablingAct := .yes
  justifiedByThisProvision := .yes
  isActOfStateGovernment := .yes
  isRegulation := .yes

private def report : RegulationReview where
  designation := designation
  market := ⟨area,.yes,.yes,.yes,.yes,.yes,.yes,.yes⟩
  reasoning := ⟨designation.id,area,.yes,.yes,.yes⟩
  otherEnactmentRequirementsForThisDesignation := .yes

private def beyond : RegulationReview := {report with designation :=
  {designation with expiry := .firstDayExcluded (date 2030 2 1)}}
private def fabricatedAuthority : RegulationReview := {report with designation :=
  {designation with content := .declaresDifferentInitialRentCap}}

private def rent : InitialRentCase where
  agreement := "Fiktiver Mietvertrag M"
  property := "Wohnung W im betrachteten Gebiet"
  area := area
  conclusion := event (date 2029 12 31)
  asOf := ⟨date 2030 2 1,0⟩
  forResidentialSpace := .yes
  legallyLocatedInTheDesignatedArea := .yes
  evaluatedInitialRentBearsOnThisContract := .yes
  noSpecialRuleChangingThisCap := .yes
  comparableRentMonthlyCents := .found 79550
  initialRentMonthlyCents := .found 87505
  rentAmountsLegallyComparableUnder558Two := .yes

private def overcharge : InitialRentCase := {rent with initialRentMonthlyCents := .found 87506}
private def later : InitialRentCase := {overcharge with conclusion := event firstDayBeyondSunset}
private def supported (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun finding => finding.id == id && finding.supported)
private def rentAboveId := "556d-initial-rent-above-applicable-cap"
private def rentWithinId := "556d-initial-rent-at-or-below-applicable-cap"

theorem thePermittedEnablingActScopeExcludesExcessTermAndDifferentPriceRule :
    report.covered.established ∧ beyond.covered.established false ∧
    supported beyond.findings "556d-sunset-exceeded" ∧
    fabricatedAuthority.covered.established false ∧
    supported fabricatedAuthority.findings "556d-content-outside-this-enabling-act" ∧
    ({report with designation := {designation with examined := event (date 2025 7 22)}}).covered.established false := by decide

theorem indicationsCanBeProvedWhileTheMarketClassificationOrReasoningRemainsOpen :
    supported ({report with market := {report.market with
      enoughRentalHousingAtReasonableConditionsEspeciallyEndangered := .unknown}}).findings "556d-indicator-unmet-growth" ∧
    !({report with market := {report.market with
      enoughRentalHousingAtReasonableConditionsEspeciallyEndangered := .unknown}}).covered.established ∧
    ({report with reasoning := {report.reasoning with
      identifiesFactsEstablishingThisMarketCondition := .no}}).covered.established false ∧
    ({report with reasoning := {report.reasoning with
      specifiesRemedialMeasuresForAreaAndRegulationPeriod := .no}}).covered.established false := by decide

theorem theRentBoundaryAndDateAreExactWithinTheProvedContractScope :
    supported (rent.findings report) rentWithinId ∧ !supported (rent.findings report) rentAboveId ∧
    supported (overcharge.findings report) rentAboveId ∧ !supported (overcharge.findings report) rentWithinId ∧
    !supported (later.findings report) rentAboveId ∧ !supported (later.findings beyond) rentAboveId ∧
    !supported (({rent with rentAmountsLegallyComparableUnder558Two := .no}).findings report) rentWithinId ∧
    !supported (({overcharge with noSpecialRuleChangingThisCap := .unknown}).findings report) rentAboveId := by decide

private def regulatoryCase (id description : String) (value : RegulationReview) : PackageCase :=
  {id := "mietbeginn-" ++ id,description,findings := value.findings,asOf := value.designation.asOf.tick?}

private def leaseCase (id description : String) (c : InitialRentCase) (f : RegulationReview := report) : PackageCase :=
  {id := "mietbeginn-" ++ id,description,findings := c.findings f,asOf := c.asOf.tick?}

def cases : List PackageCase := [
  regulatoryCase "gebietsausweisung-in-grenzen" "Eine fiktive Landesverordnung verfügt für den bezeichneten Teil einer Gemeinde über den erforderlichen örtlichen Befund, eine Begründung und eine rechtlich bestimmte Laufzeit." report,
  regulatoryCase "laut-entwurf-ueber-jahresende-hinaus" "Dieselbe fiktive Verordnung soll auch im Januar 2030 gelten. Geprüft wird ihre Deckung durch § 556d Abs. 2." beyond,
  regulatoryCase "veraenderte-bundesrechtliche-mietgrenze" "Eine fiktive Vorschrift will einen anderen Prozentsatz für die Anfangsmiete festlegen und beruft sich für diese Regelung auf § 556d Abs. 2." fabricatedAuthority,
  regulatoryCase "alt-erlassen" "Eine fiktive Verordnungsfassung wurde am Tag vor Inkrafttreten der geänderten Ermächtigung erlassen. Die damals anwendbare Fassung wird gesondert beurteilt."
    {report with designation := {designation with examined := event (date 2025 7 22)}},
  regulatoryCase "indizien-ohne-markteinordnung" "Die fiktive Akte enthält örtliche Marktindizien. Die besondere Gefährdung der Versorgung als Rechtsfrage bleibt offen."
    {report with market := {report.market with enoughRentalHousingAtReasonableConditionsEspeciallyEndangered := .unknown}},
  regulatoryCase "gruende-ohne-abhilfe" "Die rechtlich geprüfte Begründung nennt keine Abhilfemaßnahmen für Gebiet und Zeitraum."
    {report with reasoning := {report.reasoning with specifiesRemedialMeasuresForAreaAndRegulationPeriod := .no}},
  leaseCase "grenze-genau" "Bei fiktiven 795,50 Euro monatlicher Vergleichsmiete beträgt die vereinbarte Anfangsmiete genau 875,05 Euro." rent,
  leaseCase "ein-cent-zu-hoch" "Die fiktive monatliche Miete liegt einen Cent über 110 Prozent der Vergleichsmiete; ein anwendbarer Sondertatbestand ist ausgeschlossen." overcharge,
  leaseCase "abschluss-nach-auslaufen" "Der fiktive Vertrag wird am 1. Januar 2030 geschlossen. Die Modell-Verordnung endete mit Ablauf des Vortags." later,
  leaseCase "vergleichsmiete-nicht-vergleichbar" "Die bezeichneten Beträge haben unterschiedliche rechtlich beurteilte Vergleichsgrundlagen."
    {rent with rentAmountsLegallyComparableUnder558Two := .no},
  leaseCase "sondernorm-offen" "Für diese fiktive Wohnung bleibt die Anwendung einer abweichenden Regel der Mietpreisbremse offen."
    {overcharge with noSpecialRuleChangingThisCap := .unknown}]

end Examples

def package : Package := ⟨"rent-cap-and-designation","Anfangsmiete und Verordnungsermächtigung (§ 556d BGB)", Examples.cases⟩

end GermanLegalLean.BGB.RentCapAndDesignation
