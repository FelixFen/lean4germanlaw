import GermanLegalLean.Statutes.BGB.ModernisationRentIncrease

namespace GermanLegalLean.BGB.HeatPumpRentCosts

open AvoidanceGrounds (Moment Observation)
open LeaseObligationsAndRentReduction (ProjectRef)
open ModernisationRentIncrease (Works cents fact gap)
open Obligations (Datum)
open ResidentialRentAgreements (Scope)
open Std.Internal (Rat mkRat)

abbrev fullSource := "bgb.559f.1.1.full-rent-cost-basis-with-proved-ratio"
abbrev exemptionSource := "bgb.559f.1.2.building-exceptions-to-the-proof-requirement"
abbrev yearSource := "bgb.559f.1.2.1.building-erected-after-1996"
abbrev constructionSource := "bgb.559f.1.2.2.construction-under-thermal-insulation-regulation"
abbrev heatDemandSource := "bgb.559f.1.2.2.owners-proof-of-heat-demand-under-thermal-insulation-regulation"
abbrev refurbishmentSource := "bgb.559f.1.2.3.refurbished-to-section-38-standard"
abbrev temperatureSource := "bgb.559f.1.2.4.heatable-with-flow-temperature-at-most-fifty-five"
abbrev professionalSource := "bgb.559f.1.3.proof-by-qualified-contractor"
abbrev methodSource := "bgb.559f.1.4.study-standard-and-timing-of-performance-ratio"
abbrev halfSource := "bgb.559f.2.1.only-half-of-apartment-costs-without-required-proof"

inductive Route where
  | ordinary559 | special559e
  deriving BEq, Repr

structure Review where
  context : Scope
  works : Works
  building : String
  device : String
  installation : Observation
  installedOrPlacedHeatPump : Evidence := .unknown
  assessmentUnderPinnedRule : Evidence := .unknown
  route : Route
  correspondingRentRouteOtherwiseApplies : Evidence := .unknown
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.works.completed r.context,
  r.context.residential.withinForProvision .rentIncreases,
  .check "Konkretes Gebäude und tatsächlich verwendete Wärmepumpe sind identifiziert"
    (!r.building.isEmpty && !r.device.isEmpty),
  .check "Die Bewertung fällt in den Stand ab 29. Juli 2026" ((compare date("2026-07-29") r.context.atTime.day).isLE),
  fact source "Die geprüfte Fassung des § 559f gilt für diese Mieterhöhung und diese Maßnahme" r.assessmentUnderPinnedRule,
  r.installation.seen r.context.atTime "Die bezeichnete Wärmepumpe ist tatsächlich eingebaut oder aufgestellt" [source],
  (match r.installation.when?,r.works.completion.when? with
  | some installed,some completed => .check "Einbau oder Aufstellung liegt spätestens beim Abschluss der konkreten Maßnahme"
      (installed.noLaterThan completed)
  | _,_ => gap source "Zeitliche Zuordnung von Einbau oder Aufstellung und Abschluss der konkreten Maßnahme"),
  fact source "Eingebaut oder aufgestellt wurde genau die bezeichnete Wärmepumpe für diese Mietsache"
    r.installedOrPlacedHeatPump,
  fact source (match r.route with
    | .ordinary559 => "Die Mieterhöhung nach § 559 Abs. 1 ist im Übrigen rechtlich einschlägig"
    | .special559e => "Die Mieterhöhung nach § 559e Abs. 1 ist im Übrigen rechtlich einschlägig")
    r.correspondingRentRouteOtherwiseApplies]

structure BuildingFile where
  building : String
  year : Datum Nat := .unknown
  builtUnder1994Standard : Evidence := .unknown
  heatDemandBelowOrAt1994StandardProvedByOwner : Evidence := .unknown
  renovatedAndCompliesWithSection38 : Evidence := .unknown
  flowTemperatureC : Datum Rat := .unknown
  measuredAtLocalNormOutsideTemperature : Evidence := .unknown
  canHeatBuildingAtThisFlow : Evidence := .unknown
  deriving Repr

def BuildingFile.forBuilding (b : BuildingFile) (r : Review) (source : String) (test : Guard) : Guard :=
  if b.building == r.building && !b.building.isEmpty then test
  else gap source "Gebäudeakte betrifft das konkret von der Mieterhöhung betroffene Gebäude"

def BuildingFile.younger (b : BuildingFile) (r : Review) : Guard :=
  b.forBuilding r yearSource (b.year.checked "Festgestelltes Errichtungsjahr dieses Gebäudes" [yearSource]
    (fun year =>
      let firstDay := Std.Time.PlainDate.ofYearMonthDayClip (Int.ofNat year) 1 1
      if (compare r.context.atTime.day firstDay).isLT then
        fact yearSource "Angeblich tatsächliche Errichtung liegt in einem künftigen Kalenderjahr" .disputed
      else .check "Das Gebäude wurde nach 1996 errichtet" (1996 < year)))

def BuildingFile.insulatedAtConstruction (b : BuildingFile) (r : Review) : Guard :=
  b.forBuilding r constructionSource
    (fact constructionSource "Gebäude erfüllt bei Errichtung mindestens die Wärmeschutzverordnung vom 16. August 1994 in der Fassung bis 31. Januar 2002"
      b.builtUnder1994Standard)

def BuildingFile.ownsHeatDemandProof (b : BuildingFile) (r : Review) : Guard :=
  b.forBuilding r heatDemandSource
    (fact heatDemandSource "Der Eigentümer hat für dieses Gebäude einen die Anforderungen dieser Fassung nicht überschreitenden Jahres-Heizwärmebedarf nachgewiesen"
      b.heatDemandBelowOrAt1994StandardProvedByOwner)

def BuildingFile.refurbished (b : BuildingFile) (r : Review) : Guard :=
  b.forBuilding r refurbishmentSource
    (fact refurbishmentSource "Nach der konkret festgestellten Sanierung erfüllt das Gebäude mindestens § 38 GModG"
      b.renovatedAndCompliesWithSection38)

def BuildingFile.lowTemperature (b : BuildingFile) (r : Review) : Guard :=
  b.forBuilding r temperatureSource (.all [
    fact temperatureSource "Die genannte erforderliche Vorlauftemperatur ist für die örtliche Norm-Außentemperatur ermittelt"
      b.measuredAtLocalNormOutsideTemperature,
    fact temperatureSource "Die belegte Vorlauftemperatur reicht dort zur Heizung dieses Gebäudes aus"
      b.canHeatBuildingAtThisFlow,
    b.flowTemperatureC.checked "Belegte Vorlauftemperatur in Grad Celsius" [temperatureSource]
      (fun temperature => .check "Die Vorlauftemperatur liegt bei maximal 55 Grad Celsius" (decide (temperature ≤ mkRat 55 1)))])

def BuildingFile.exempts (b : BuildingFile) (r : Review) : Guard := .any [
  b.younger r,b.insulatedAtConstruction r,b.ownsHeatDemandProof r,b.refurbished r,b.lowTemperature r]

inductive Procedure where
  | vdi4650Sheet1CorrectionAugust2024 (proved : Evidence)
  | comparable (name : String) (legallyComparable : Evidence)
  | other | unknown | disputed
  deriving Repr

def Procedure.qualifies : Procedure → Guard
  | .vdi4650Sheet1CorrectionAugust2024 checked =>
    fact methodSource "Ermittelt nach VDI 4650 Blatt 1 Berichtigung 2024-08" checked
  | .comparable name compared => .all [
    .check "Vergleichbares Ermittlungsverfahren ist konkret bezeichnet" !name.isEmpty,
    fact methodSource "Das bezeichnete Verfahren ist mit dem gesetzlichen Ermittlungsverfahren vergleichbar" compared]
  | .other => .bottom
  | .unknown => gap methodSource "Verfahren zur Ermittlung der Jahresarbeitszahl"
  | .disputed => fact methodSource "Angewendetes Ermittlungsverfahren ist streitig" .disputed

structure TechnicalProof where
  project : ProjectRef
  device : String
  professional : String
  documentedFor : String
  assessment : Observation
  commissioning : Observation
  proofPresented : Observation
  procedure : Procedure := .unknown
  ratio : Datum Rat := .unknown
  byCompetentContractor : Evidence := .unknown
  notFromOperatingValues : Evidence := .unknown
  assessmentEarlierIfSharedTime : Evidence := .unknown
  installationBeforeCommissioningIfSharedTime : Evidence := .unknown
  postCommissioningTimingLegallyAccepted : Evidence := .unknown
  legallyProvidedForThisRent : Evidence := .unknown
  deriving Repr

def TechnicalProof.commissioningConsistent (p : TechnicalProof) (r : Review) : Guard :=
  match r.installation.when?,p.commissioning with
  | some _,.absent => .top
  | some installed,.occurred commissioned => .all [
    p.commissioning.seen r.context.atTime "Festgestellte Inbetriebnahme genau dieser Anlage" [methodSource],
    if installed.noLaterThan commissioned && commissioned.noLaterThan installed then
      fact methodSource "Inbetriebnahme folgte bei derselben Zeitmarke auf Einbau oder Aufstellung"
        p.installationBeforeCommissioningIfSharedTime
    else if installed.noLaterThan commissioned then .top
    else fact methodSource "Die Feststellungen setzen die Inbetriebnahme vor den Einbau derselben Anlage" .disputed]
  | _,.disputed => fact methodSource "Inbetriebnahme der konkreten Wärmepumpe ist streitig" .disputed
  | _,_ => gap methodSource "Einbau und Inbetriebnahme genau dieser Wärmepumpe sind zeitlich zugeordnet"

def TechnicalProof.designTiming (p : TechnicalProof) : Guard :=
  match p.assessment.when?,p.commissioning with
  | some _,.absent => .top
  | some assessed,.occurred commissioned =>
    if assessed.noLaterThan commissioned && commissioned.noLaterThan assessed then
      match p.assessmentEarlierIfSharedTime with
      | .yes => .top
      | .no => fact methodSource "Die spätere Ermittlung innerhalb derselben Zeitmarke ist rechtlich gerechtfertigt"
          p.postCommissioningTimingLegallyAccepted
      | .unknown => gap methodSource "Reihenfolge von technischer Ermittlung und Inbetriebnahme in derselben Zeitmarke"
      | .disputed => fact methodSource "Reihenfolge bei derselben Zeitmarke ist streitig" .disputed
    else if assessed.noLaterThan commissioned then .top
    else fact methodSource "Der spätere Ermittlungszeitpunkt ist im konkreten Fall nach der Regel zur Ermittlung rechtlich gerechtfertigt"
      p.postCommissioningTimingLegallyAccepted
  | _,.disputed => fact methodSource "Zeitliche Reihenfolge von Ermittlung und Inbetriebnahme ist streitig" .disputed
  | _,_ => gap methodSource "Zeitliche Reihenfolge von Ermittlung und Inbetriebnahme ist ermittelt"

def TechnicalProof.forDevice (p : TechnicalProof) (r : Review) : Guard :=
  .check "Nachweis, fachliche Bearbeitung und Mietverhältnis sind der konkreten Wärmepumpe zugeordnet"
    (p.project == r.works.project && p.device == r.device && !p.professional.isEmpty && p.documentedFor == r.context.lease.key.tenant)

def TechnicalProof.professionalProof (p : TechnicalProof) (r : Review) : Guard := .all [
  p.forDevice r,p.proofPresented.seen r.context.atTime "Konkreter technischer Nachweis ist vorgelegt" [professionalSource],
  fact professionalSource "Die technische Feststellung stammt für diesen Nachweis von einem Fachunternehmer"
    p.byCompetentContractor]

def TechnicalProof.designStudy (p : TechnicalProof) (r : Review) : Guard := .all [
  p.forDevice r,p.assessment.seen r.context.atTime "Die Ermittlung ist für die konkrete Wärmepumpe tatsächlich erfolgt" [methodSource],
  p.commissioningConsistent r,p.designTiming,p.procedure.qualifies,
  fact methodSource "Die Ermittlung beruht auf dem vorgesehenen Verfahren ohne Ersatz durch gemessene Betriebswerte"
    p.notFromOperatingValues]

def TechnicalProof.qualifies (p : TechnicalProof) (r : Review) : Guard :=
  .all [
    p.professionalProof r,p.designStudy r,
    (match p.assessment.when?,p.proofPresented.when? with
    | some assessed,some presented => .check "Technischer Nachweis wurde erst seit seiner Ermittlung vorgelegt"
        (assessed.noLaterThan presented)
    | _,_ => gap fullSource "Zeitliche Zuordnung von Ermittlung und Vorlage dieses Nachweises"),
    fact fullSource "Die festgestellte Vorlage gilt als konkreter Nachweis gegenüber dem zugeordneten Mieter"
      p.legallyProvidedForThisRent,
    p.ratio.checked "Mit dem verwendeten Verfahren ermittelte Jahresarbeitszahl dieser Wärmepumpe" [fullSource]
      (fun ratio => .check "Die ermittelte Jahresarbeitszahl beträgt mindestens 2,5" (decide (mkRat 5 2 ≤ ratio)))]

structure ProofFile where
  submitted : List TechnicalProof := []
  allRelevantProofsExamined : Evidence := .unknown
  deriving Repr

def ProofFile.assess (p : ProofFile) (evaluate : TechnicalProof → Guard) : Guard :=
  .any (p.submitted.map evaluate ++ [match p.allRelevantProofsExamined with
    | .yes => .bottom
    | .disputed => fact fullSource "Vollständige Behandlung aller Nachweise ist streitig" .disputed
    | _ => gap fullSource "Weitere einschlägige Nachweise sind ausgewertet"])

def ProofFile.supplies (p : ProofFile) (r : Review) : Guard := p.assess (·.qualifies r)

def Review.proofOrExemption (r : Review) (b : BuildingFile) (p : ProofFile) : Guard :=
  .any [p.supplies r,b.exempts r]

structure AllocatedCosts where
  project : ProjectRef
  device : String
  amountCents : Datum Nat := .unknown
  exactlyThisApartmentsHeatPumpCost : Evidence := .unknown
  deriving Repr

def AllocatedCosts.assessed (c : AllocatedCosts) (r : Review) (source : String) : Guard := .all [
  .check "Kosten gehören zur konkreten Wohnung, Anlage und Modernisierung"
    (c.project == r.works.project && c.device == r.device),
  fact source "Aufgewendete Kosten der Anlage sind dieser Wohnung in der Fallprüfung zugeordnet"
    c.exactlyThisApartmentsHeatPumpCost,
  c.amountCents.checked "Für diese Wohnung aufgewendeter Betrag vor den weiteren gesetzlichen Berechnungsschritten"
    [source] (fun _ => .top)]

def Review.fullCostBasis (r : Review) (b : BuildingFile) (p : ProofFile) (c : AllocatedCosts) : Guard × Option Rat :=
  let g := Guard.all [r.scope fullSource,r.proofOrExemption b p,c.assessed r fullSource]
  (g,if g.established then c.amountCents.value?.map cents else none)

def Review.halfCostBasis (r : Review) (b : BuildingFile) (p : ProofFile) (c : AllocatedCosts) : Guard × Option Rat :=
  let g := Guard.all [r.scope halfSource,.deny (r.proofOrExemption b p),c.assessed r halfSource]
  (g,if g.established then c.amountCents.value?.map (fun amount => cents amount * mkRat 1 2) else none)

end GermanLegalLean.BGB.HeatPumpRentCosts
