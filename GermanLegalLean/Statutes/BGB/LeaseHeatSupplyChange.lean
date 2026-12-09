import GermanLegalLean.Statutes.BGB.LeaseOperatingStatements
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.LeaseHeatSupplyChange

open LeaseOperatingCosts (fact gap observed OrdinanceIssuer)
open LeaseOperatingStatements (tenantDeadlineSource)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open LeaseTermEndAndRenewal (CivilOccurrence)
open LeaseNoticeEvidence (Access)

abbrev transferSource := "bgb.556c.1.1.tenant-bears-qualifying-commercial-heat-supply-costs"
abbrev efficiencySource := "bgb.556c.1.1.1.more-efficient-supply-from-new-installation-or-network"
abbrev costSource := "bgb.556c.1.1.2.no-cost-increase-over-previous-self-supply"
abbrev operationsSource := "bgb.556c.1.2.alternative-improved-operation-at-eighty-percent-utilisation"
abbrev noticeSource := "bgb.556c.2.1.notice-in-text-form-three-months-before-change"
abbrev delegationSource := "bgb.556c.3.1.federal-ordinance-power-without-bundesrat-consent"
abbrev interestsSource := "bgb.556c.3.2.appropriate-regard-for-landlord-tenant-and-supplier"
abbrev departureSource := "bgb.556c.4.1.adverse-departure-is-ineffective"

private def emit (id : String) (refs : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"556c-" ++ id, refs, subject, outcome, g, if g.established then time else none⟩

inductive HeatRoute where
  | residential
  | correspondingNonResidentialRooms (coveredBy578ParagraphTwo : Evidence)
  | correspondingProviderRooms (coveredBy578ParagraphThree : Evidence)
  | unknown | disputed
  deriving Repr

def HeatRoute.applicability (route : HeatRoute) (l : LeaseContext) (atTime : Tick) (src : String) : Guard :=
  let contract := match l.formation.established with
    | .yes => l.contract atTime src
    | e => fact src "Maßgeblicher Vertragsschluss für genau dieses Mietverhältnis" e
  let otherRooms := match l.kind with
    | .nonResidentialRooms => fact src "Der Mietvertrag ist rechtlich als Raumvermietung außerhalb Wohnraummiete belegt" l.identifiedKind
    | .otherProperty | .residential => .deny (fact src "Eine andere Rechtsklasse der Mietsache ist belegt"
        (if l.identifiedKind == .no then .unknown else l.identifiedKind))
    | .unresolved => gap src "Rechtlich einschlägige Mietobjektklasse"
    | .disputed => fact src "Rechtliche Einordnung der mietvertraglich bezeichneten Räume ist streitig" .disputed
  .all [contract, match route with
    | .residential => l.residential src
    | .correspondingNonResidentialRooms e => .all [otherRooms,
        fact src "§ 578 Abs. 2 Satz 2 ist auf diese Raummiete zeitlich und sachlich anwendbar" e]
    | .correspondingProviderRooms e => .all [otherRooms,
        fact src "Der Trägervertrag fällt zum maßgeblichen Zeitpunkt unter § 578 Abs. 3 Satz 1" e]
    | .unknown => gap src "Maßgebliche direkte oder entsprechende mietrechtliche Anwendungsroute"
    | .disputed => fact src "Anwendungsroute des § 556c ist für dieses Mietverhältnis streitig" .disputed]

inductive EnergyService where
  | heat | hotWater | both | unresolved | disputed
  deriving Repr, BEq

structure HeatRef where
  lease : LeaseRef
  building : String
  id : String
  service : EnergyService
  deriving Repr, BEq

def HeatRef.label (r : HeatRef) : String := r.lease.subject ++ " · " ++ r.building ++ " · " ++ r.id

structure HeatTransition where
  ref : HeatRef
  lease : LeaseContext
  route : HeatRoute
  evaluatedAt : Tick
  supplier : String
  plannedStart : Datum Tick := .unknown
  actualStart : Occurrence
  tenantMustBearPreviousHeatingCosts : Evidence := .unknown
  landlordPreviouslySuppliedDirectly : Evidence := .unknown
  independentCommercialSupplyByThisSupplier : Evidence := .unknown
  statutoryRegimeGovernsThisChange : Evidence := .unknown
  deriving Repr

def HeatTransition.arises (r : HeatTransition) (source : String) : Guard :=
  if r.ref.lease != r.lease.key || r.ref.id.isEmpty || r.ref.building.isEmpty || r.supplier.isEmpty ||
      r.supplier == r.lease.key.landlord || r.supplier == r.lease.key.tenant then
    gap source "Mietobjekt, konkreter Versorgungsvorgang und gesonderter Wärmelieferant des bezeichneten Mietverhältnisses"
  else .all [r.route.applicability r.lease r.evaluatedAt source,
    (match r.ref.service with
     | .heat | .hotWater | .both => .top
     | .unresolved => gap source "Wärme, Warmwasser oder gemeinsam betrachtete Kostengruppe"
     | .disputed => fact source "Gegenstand der umgestellten Wärmeversorgung ist streitig" .disputed),
    fact source "Der Mieter muss die bisherigen Betriebskosten dieser Wärme- oder Warmwasserversorgung tragen"
      r.tenantMustBearPreviousHeatingCosts,
    fact source "Der Vermieter hat diese Versorgung bisher als Eigenversorgung erbracht" r.landlordPreviouslySuppliedDirectly,
    fact source "Die Versorgung wird auf die eigenständig gewerbliche Lieferung des bezeichneten Lieferanten umgestellt"
      r.independentCommercialSupplyByThisSupplier,
    fact source "Die gesetzliche Regelung bestimmt gerade diese Umstellung und die betroffene Kostengruppe"
      r.statutoryRegimeGovernsThisChange]

structure SupplyEfficiency where
  supply : HeatRef
  supplier : String
  evaluatedAt : Tick
  fromNewInstallationBuiltByThisSupplier : Evidence := .unknown
  suppliedFromHeatingNetwork : Evidence := .unknown
  deliveryIncreasesEnergyEfficiency : Evidence := .unknown
  deriving Repr

def SupplyEfficiency.qualified (s : SupplyEfficiency) (r : HeatTransition) : Guard :=
  let src := efficiencySource
  if s.supply != r.ref || s.supplier != r.supplier || s.evaluatedAt != r.evaluatedAt then
    gap src "Effizienz- und Lieferwegbeurteilung für dieselbe Umstellung und denselben Lieferanten"
  else .all [fact src "Die Wärme wird in der konkret bezeichneten Versorgung mit verbesserter Effizienz geliefert"
      s.deliveryIncreasesEnergyEfficiency,
    .any [fact src "Die Wärme wird aus einer vom konkreten Lieferanten errichteten neuen Anlage geliefert"
        s.fromNewInstallationBuiltByThisSupplier,
      fact src "Die Wärme wird aus einem Wärmenetz geliefert" s.suppliedFromHeatingNetwork]]

structure PreviousPlantYield where
  supply : HeatRef
  plant : String
  evaluatedAt : Tick
  assessedThrough : Tick
  comparisonEnergyInput : Datum Nat := .unknown
  usefulDeliveredEnergy : Datum Nat := .unknown
  quantitiesEstablishTheLegallyRelevantAnnualYield : Evidence := .unknown
  deriving Repr

def PreviousPlantYield.reachesEightyPercent (m : PreviousPlantYield) (r : HeatTransition) : Guard :=
  let src := operationsSource
  if m.supply != r.ref || m.plant.isEmpty || m.evaluatedAt != r.evaluatedAt then
    gap src "Vorherige bestehende Anlage und ihr maßgeblicher Jahresnutzungsgrad für diese konkrete Umstellung"
  else
    let relevantTime := if r.actualStart.established == .yes then some r.actualStart.atTime else r.plannedStart.value?
    let relation := match relevantTime with
      | some boundary =>
        if m.assessedThrough < boundary && m.assessedThrough ≤ r.evaluatedAt then .top else
          gap src "Rechtlich einschlägiger Jahresnutzungsgrad vor der Umstellung und bis zur Bewertung festgestellt"
      | none => gap src "Bezeichneter Umstellungszeitpunkt für den vorherigen Anlagenzustand"
    let qualification := if m.quantitiesEstablishTheLegallyRelevantAnnualYield == .no then .unknown
      else m.quantitiesEstablishTheLegallyRelevantAnnualYield
    let evidence : Guard := .all [relation,fact src "Die Energiemengen ergeben den rechtlich maßgeblichen Jahresnutzungsgrad der bisherigen Anlage"
      qualification]
    if !evidence.established then evidence else
      m.comparisonEnergyInput.checked "Energiemenge im Nenner des Jahresnutzungsgrads" [src] fun denominator =>
        m.usefulDeliveredEnergy.checked "Nutzenergie in derselben rechtlich bestimmten Einheit" [src] fun numerator =>
          if denominator == 0 then fact src "Null als Bezugsmenge erlaubt keinen belegten Jahresnutzungsgrad" .disputed
          else .check "Der Jahresnutzungsgrad erreicht mindestens 80 Prozent" (80 * denominator ≤ 100 * numerator)

structure OperationsImprovement where
  supply : HeatRef
  supplier : String
  plant : String
  evaluatedAt : Tick
  operationsImprovedForThisPlant : Evidence := .unknown
  deriving Repr

def OperationsImprovement.qualified (o : OperationsImprovement) (m : PreviousPlantYield) (r : HeatTransition) : Guard :=
  let src := operationsSource
  if o.supply != r.ref || o.supplier != r.supplier || o.plant != m.plant || o.evaluatedAt != r.evaluatedAt then
    gap src "Feststellung verbesserter Betriebsführung gerade dieser weiterverwendeten Anlage durch den Lieferanten"
  else fact src "Der Lieferant verbessert die Betriebsführung der bislang bestehenden Anlage im rechtlich gebotenen Umfang"
    o.operationsImprovedForThisPlant

structure ComparativeHeatingCosts where
  supply : HeatRef
  evaluatedAt : Tick
  comparisonId : String
  previousSelfSupplyCents : Datum Nat := .unknown
  proposedDeliveryCents : Datum Nat := .unknown
  determinedComparablyForTheSameHeatAndBuilding : Evidence := .unknown
  deriving Repr

def ComparativeHeatingCosts.within (c : ComparativeHeatingCosts) (r : HeatTransition) : Guard :=
  let src := costSource
  if c.supply != r.ref || c.evaluatedAt != r.evaluatedAt || c.comparisonId.isEmpty then
    gap src "Kostenvergleich derselben Umstellung für das richtige Objekt und die rechtlich einschlägige Wärmemenge"
  else if c.determinedComparablyForTheSameHeatAndBuilding != .yes then
    fact src "Die Kosten beider Versorgungsarten sind für dieselbe rechtlich maßgebliche Wärmemenge und den erfassten Gebäudekreis vergleichbar ermittelt"
      (if c.determinedComparablyForTheSameHeatAndBuilding == .no then .unknown else c.determinedComparablyForTheSameHeatAndBuilding)
  else
    c.previousSelfSupplyCents.checked "Vergleichbare frühere Betriebskosten der Eigenversorgung in Cent" [src] fun previous =>
      c.proposedDeliveryCents.checked "Vergleichbare Kosten der Wärmelieferung in Cent" [src] fun supply =>
        .check s!"Vergleichbare Lieferkosten von {supply} Cent übersteigen die {previous} Cent der bisherigen Eigenversorgung nicht"
          (supply ≤ previous)

structure HeatCostReview where
  transition : HeatTransition
  ordinary : SupplyEfficiency
  existingPlant : Option PreviousPlantYield := none
  operations : Option OperationsImprovement := none
  comparison : ComparativeHeatingCosts
  deriving Repr

def HeatCostReview.mayUseOperationsRoute (v : HeatCostReview) : Guard :=
  match v.existingPlant with
  | some m => m.reachesEightyPercent v.transition
  | none => gap operationsSource "Rechtlich maßgeblicher Jahresnutzungsgrad der bereits vorhandenen Anlage"

def HeatCostReview.operationsQualified (v : HeatCostReview) : Guard :=
  let operations := match v.existingPlant,v.operations with
    | some m,some o => o.qualified m v.transition
    | _,_ => gap operationsSource "Durch den Wärmelieferanten im Einzelnen verbesserte Betriebsführung der bestehenden Anlage"
  .all [v.mayUseOperationsRoute,operations]

def HeatCostReview.tenantBears (v : HeatCostReview) : Guard :=
  let r := v.transition
  .all [r.arises transferSource,observed r.actualStart r.evaluatedAt transferSource "Geprüfte Umstellung wurde tatsächlich durchgeführt",
    .any [v.ordinary.qualified r,v.operationsQualified],v.comparison.within r]

def HeatCostReview.findings (v : HeatCostReview) : List (Branch String) :=
  let r := v.transition
  let subject := r.ref.label
  let costs := v.comparison.within r
  let time := some r.evaluatedAt
  [emit "new-installation-or-network-meets-efficiency-test" [efficiencySource,transferSource] subject
      "Die qualifizierte Lieferung aus der bezeichneten neuen Anlage oder aus dem Wärmenetz erfolgt mit verbesserter Effizienz."
      (.all [r.arises efficiencySource,v.ordinary.qualified r]) time,
   emit "improved-operations-route-is-available" [operationsSource,transferSource] subject
      "Bei nachgewiesenem Jahresnutzungsgrad von mindestens 80 Prozent darf der Lieferant stattdessen die Betriebsführung verbessern."
      (.all [r.arises operationsSource,v.mayUseOperationsRoute]) time,
   emit "delivery-costs-do-not-exceed-previous-self-supply" [costSource,transferSource] subject
      "Die vergleichbar ermittelten Wärmelieferkosten überschreiten die Betriebskosten der Eigenversorgung nicht."
      (.all [r.arises costSource,costs]) time,
   emit "cost-increase-prevents-this-statutory-transfer" [costSource,transferSource] subject
      "Die festgestellte Überschreitung der bisherigen Betriebskosten hindert die Umlage nach § 556c Abs. 1."
      (.all [r.arises costSource,.deny costs]) time,
   emit "tenant-bears-costs-of-the-qualifying-heat-supply" [transferSource,efficiencySource,costSource,operationsSource] subject
      "Der Mieter hat die Kosten dieser qualifizierten Wärmelieferung als Betriebskosten zu tragen."
      v.tenantBears (some r.actualStart.atTime)]

structure AnnouncementDeadline where
  supply : HeatRef
  plannedStart : Tick
  firstTooLateForThreeMonthNotice : Tick
  legallyDeterminedFirstTooLate : Evidence := .unknown
  deriving Repr

def AnnouncementDeadline.applies (d : AnnouncementDeadline) (r : HeatTransition) : Guard :=
  let src := noticeSource
  if d.supply != r.ref then gap src "Dreimonatsfrist für genau diese Umstellung"
  else .all [fact src "Zeitmarke für die erste verspätete Ankündigung ist für diese geplante Umstellung rechtlich bestimmt"
      d.legallyDeterminedFirstTooLate,
    r.plannedStart.checked "Kalendarisch bestimmter geplanter Umstellungstermin" [src] fun planned =>
      .check "Fristbeleg betrifft den geplanten Umstellungstermin und liegt davor"
        (d.plannedStart == planned && d.firstTooLateForThreeMonthNotice < planned)]

structure AnnouncementContents where
  typeOfFutureHeatDelivery : Evidence := .unknown
  projectedEfficiencyOrImprovedOperation : Evidence := .unknown
  comparableCostsAndCalculation : Evidence := .unknown
  intendedChangeDate : Evidence := .unknown
  supplyPricesAndAnyPriceChangeClause : Evidence := .unknown
  deriving Repr

def AnnouncementContents.allRequired (c : AnnouncementContents) : Guard := .all [
  fact noticeSource "Art der künftigen Wärmelieferung ist im Ankündigungstext enthalten" c.typeOfFutureHeatDelivery,
  fact noticeSource "Voraussichtliche energetische Effizienz oder verbesserte Betriebsführung ist angegeben" c.projectedEfficiencyOrImprovedOperation,
  fact noticeSource "Kostenvergleich mit den tragenden Annahmen und Berechnungen ist angegeben" c.comparableCostsAndCalculation,
  fact noticeSource "Der geplante Umstellungszeitpunkt ist angegeben" c.intendedChangeDate,
  fact noticeSource "Preise und die gegebenenfalls vorgesehenen Preisänderungsklauseln sind angegeben" c.supplyPricesAndAnyPriceChangeClause]

structure HeatAnnouncement where
  supply : HeatRef
  id : String
  landlord : String
  tenant : String
  document : Form.DeclarationFacts
  contents : AnnouncementContents
  access : Option Access := none
  legallyAnnouncesExactlyThePlannedSwitch : Evidence := .unknown
  deriving Repr

def HeatAnnouncement.withReceipt (n : HeatAnnouncement) (r : HeatTransition) (file : Receipt.Case) : HeatAnnouncement :=
  {n with access := if file.asOf ≤ r.evaluatedAt then some (.fromReceipt file) else none}

def HeatAnnouncement.accessAt (n : HeatAnnouncement) (r : HeatTransition) : Guard × Option Tick :=
  Access.recorded n.access n.id n.tenant r.evaluatedAt noticeSource

def HeatAnnouncement.valid (n : HeatAnnouncement) (d : AnnouncementDeadline) (r : HeatTransition) : Guard :=
  let src := noticeSource
  if n.supply != r.ref || n.landlord != r.lease.key.landlord || n.tenant != r.lease.key.tenant || n.id.isEmpty then
    gap src "Umstellungsankündigung dieses Vermieters gegenüber diesem Mieter"
  else
    let (access,time) := n.accessAt r
    let atTime := match time with
      | some received =>
        if d.legallyDeterminedFirstTooLate == .yes then
          .check "Zugang wahrt den geprüften zeitlichen Vorlauf von drei Monaten" (received < d.firstTooLateForThreeMonthNotice)
        else gap src "Ablauf des rechtlich geprüften Dreimonatsvorlaufs"
      | none => gap src "Ablauf des rechtlich geprüften Dreimonatsvorlaufs und konkreter Zugang"
    .all [r.arises src,d.applies r,Form.textForm {declarations := .single n.document},n.contents.allRequired,
      fact src "Die Erklärung kündigt rechtlich die konkrete Umstellung mit ihrer eindeutig bestimmten Reichweite an"
        n.legallyAnnouncesExactlyThePlannedSwitch,access,atTime]

def announcementFindings (n : HeatAnnouncement) (d : AnnouncementDeadline) (r : HeatTransition) : List (Branch String) :=
  let subject := r.ref.label
  [emit "landlord-must-announce-in-text-form-three-months-in-advance" [noticeSource] subject
      "Der Vermieter muss diese Umstellung spätestens drei Monate vorher in Textform ankündigen."
      (r.arises noticeSource) (r.plannedStart.value?),
   emit "specific-heat-announcement-satisfies-the-required-advance-notice" [noticeSource] subject
      "Die bezeichnete Umstellungsankündigung erfüllt Textform, Monatsvorlauf und die zugeordneten Inhaltsanforderungen."
      (n.valid d r) (n.accessAt r).2]

structure HeatingObjectionStart where
  supply : HeatRef
  bill : String
  legallyCommunicatedHeatingAccount : CivilOccurrence
  properCorrectiveNotice : Option CivilOccurrence := none
  heatingAccountLegallyBoundToSwitch : Evidence := .unknown
  originallyInadequateAnnouncementIsEstablished : Evidence := .unknown
  correctiveNoticeMeetsRequirementsOfSection11 : Evidence := .unknown
  deriving Repr

def HeatingObjectionStart.earliestPermittedStart (s : HeatingObjectionStart) (r : HeatTransition) : Option Tick := do
  if !(r.route.applicability r.lease r.evaluatedAt noticeSource).established ||
      s.supply != r.ref || s.bill.isEmpty || s.heatingAccountLegallyBoundToSwitch != .yes ||
      s.originallyInadequateAnnouncementIsEstablished != .yes || s.correctiveNoticeMeetsRequirementsOfSection11 != .yes then none else do
    let corrected ← s.properCorrectiveNotice
    if !(s.legallyCommunicatedHeatingAccount.verifiedThrough r.evaluatedAt noticeSource "Wärmelieferkostenabrechnung tatsächlich zugegangen").established ||
      !(corrected.verifiedThrough r.evaluatedAt noticeSource "Anforderungsgerechte nachgeholte Mitteilung tatsächlich erhalten").established then none
    else some (max s.legallyCommunicatedHeatingAccount.event.atTime corrected.event.atTime)

def HeatingObjectionStart.finding (s : HeatingObjectionStart) (r : HeatTransition) : Branch String :=
  let time := s.earliestPermittedStart r
  let subject := r.ref.label ++ " · " ++ s.bill
  emit "heating-objection-period-cannot-start-before-account-and-corrective-notice" [noticeSource,tenantDeadlineSource] subject
    "Nach unzureichender Ankündigung beginnt die Einwendungsfrist für diese Wärmelieferkosten frühestens nach Zugang sowohl der Abrechnung als auch der rechtlich anforderungsgerechten Mitteilung."
    (match time with | some _ => .top | none => gap noticeSource "Rechtlich qualifizierte Nachholung der Ankündigung und mitgeteilte Abrechnung für genau diese Wärmelieferkosten")
    time

inductive HeatRegulationMatter where
  | heatSupplyContractsAfterConversion | requirementsForConversionAndAnnouncement | both
  | other | unresolved | disputed
  deriving Repr

structure HeatRegulationReview where
  id : String
  issuer : OrdinanceIssuer
  subject : HeatRegulationMatter
  landlordInterestsAppropriatelyConsidered : Evidence := .unknown
  tenantInterestsAppropriatelyConsidered : Evidence := .unknown
  supplierInterestsAppropriatelyConsidered : Evidence := .unknown
  deriving Repr

def HeatRegulationReview.authority (v : HeatRegulationReview) : Guard :=
  let src := delegationSource
  .all [.check "Die bezeichnete Verordnungsregel ist bestimmt" !v.id.isEmpty,
    (match v.issuer with
     | .federalGovernment => .top
     | .landGovernment | .otherBody => .bottom
     | .unknown => gap src "Bundesregierung als bezeichnetes Verordnungsorgan"
     | .disputed => fact src "Identität des handelnden Verordnungsorgans ist streitig" .disputed),
    (match v.subject with
     | .heatSupplyContractsAfterConversion | .requirementsForConversionAndAnnouncement | .both => .top
     | .other => .bottom
     | .unresolved => gap src "Rechtsverordnung zu Wärmelieferverträgen und den Anforderungen der Umstellung"
     | .disputed => fact src "Gegenstand der Verordnung ist streitig" .disputed)]

def HeatRegulationReview.findings (v : HeatRegulationReview) : List (Branch String) :=
  let balance := .all [fact interestsSource "Belange der Vermieter sind angemessen berücksichtigt" v.landlordInterestsAppropriatelyConsidered,
    fact interestsSource "Belange der Mieter sind angemessen berücksichtigt" v.tenantInterestsAppropriatelyConsidered,
    fact interestsSource "Belange der Wärmelieferanten sind angemessen berücksichtigt" v.supplierInterestsAppropriatelyConsidered]
  [emit "federal-government-may-regulate-these-subjects-without-bundesrat-consent" [delegationSource] v.id
      "Die Bundesregierung darf über den bezeichneten Wärmeliefergegenstand eine Rechtsverordnung ohne Zustimmung des Bundesrates erlassen."
      v.authority,
   emit "regulation-must-consider-all-three-groups-appropriately" [interestsSource,delegationSource] v.id
      "Bei dieser Verordnung sind die Belange der Vermieter, Mieter und Wärmelieferanten angemessen zu berücksichtigen."
      v.authority,
   emit "appropriate-regard-for-all-three-groups-is-established" [interestsSource,delegationSource] v.id
      "Für die bezeichnete Regel sind die Belange aller drei Gruppen nach rechtlicher Prüfung angemessen berücksichtigt."
      (.all [v.authority,balance])]

structure HeatClause where
  lease : LeaseRef
  id : String
  atTime : Tick
  termActuallyAgreed : Evidence := .unknown
  departsFromSectionToTenantsDisadvantage : Evidence := .unknown
  deriving Repr

def HeatClause.ineffectiveness (e : HeatClause) (r : HeatTransition) : Branch String :=
  let src := departureSource
  let subject := r.ref.label ++ " · " ++ e.id
  let scope := match r.route with
    | .residential => r.route.applicability r.lease e.atTime src
    | .correspondingNonResidentialRooms _ | .correspondingProviderRooms _ => r.lease.residential src
    | .unknown => gap src "Unmittelbare Geltung des § 556c Abs. 4 in diesem Wohnraummietverhältnis"
    | .disputed => fact src "Rechtlich einschlägiger unmittelbarer Geltungsbereich ist streitig" .disputed
  let applies := if e.lease != r.lease.key || e.id.isEmpty || e.atTime != r.evaluatedAt then
    gap src "Vereinbarung und Mietverhältnis sind der konkreten Inhaltsprüfung zugeordnet"
  else .all [scope,fact src "Die bezeichnete Vereinbarung über die Wärmelieferung ist belegt" e.termActuallyAgreed,
    fact src "Die Vereinbarung weicht im konkret geprüften Punkt zum Nachteil des Mieters von § 556c ab"
      e.departsFromSectionToTenantsDisadvantage]
  emit "tenant-adverse-agreement-is-ineffective" [src] subject
    "Die nachteilige Abweichung ist nach § 556c Abs. 4 unwirksam." applies (some e.atTime)

namespace Examples

open LeaseTermEndAndRenewal (startOfDayTick)
open AvoidanceGrounds (Moment)

private def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month date

private def tick (date : Deadlines.Date) : Tick := (startOfDayTick date).getD 0
private def dateOccurrence (name : String) (date : Deadlines.Date) : CivilOccurrence :=
  ⟨⟨name,tick date,.yes⟩,(⟨date,0⟩ : Moment)⟩

private def key : LeaseRef := ⟨"Wohnraummietvertrag U91","Wohnung mit zentraler Wärmeversorgung","Vermieter Neil","Mieterin Sonia"⟩
private def evaluation := tick (day 2027 6 30)
private def formation := tick (day 2024 1 4)
private def lease : LeaseContext :=
  ⟨key,⟨"Zugeordneter Vertragsschluss",formation,.yes⟩,⟨formation,none,evaluation,.yes⟩,evaluation,.residential,.yes,.yes,.yes⟩
private def uniformChange := tick (day 2026 10 1)
private def heat : HeatRef := ⟨key,"Haus am Park 15","Umstellung W54",.heat⟩
private def externalSupplier := "Stadtwerke Nord"
private def change : HeatTransition :=
  ⟨heat,lease,.residential,evaluation,externalSupplier,.found uniformChange,⟨"Tatsächliche Umstellung W54",uniformChange,.yes⟩,
    .yes,.yes,.yes,.yes⟩
private def newInstallation : SupplyEfficiency := ⟨heat,externalSupplier,evaluation,.yes,.no,.yes⟩
private def network : SupplyEfficiency := ⟨heat,externalSupplier,evaluation,.no,.yes,.yes⟩
private def noOrdinaryRoute : SupplyEfficiency := ⟨heat,externalSupplier,evaluation,.no,.no,.yes⟩
private def comparator : ComparativeHeatingCosts :=
  ⟨heat,evaluation,"Kostenvergleich K3 für dieselbe rechtlich ermittelte Nutzwärme",.found 120000,.found 120000,.yes⟩
private def existing : PreviousPlantYield :=
  ⟨heat,"Bestehende Wärmeübergabestelle A7",evaluation,tick (day 2026 5 31),.found 100000,.found 80000,.yes⟩
private def operations : OperationsImprovement := ⟨heat,externalSupplier,existing.plant,evaluation,.yes⟩
private def newSupply : HeatCostReview := ⟨change,newInstallation,none,none,comparator⟩
private def operatingSupply : HeatCostReview := ⟨change,noOrdinaryRoute,some existing,some operations,comparator⟩

private def lastNotice := tick (day 2026 6 29)
private def firstTooLate := tick (day 2026 7 2)
private def schedule : AnnouncementDeadline := ⟨heat,uniformChange,firstTooLate,.yes⟩
private def form : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes }
private def announcementId := "Umstellungsankündigung N3"
private def certifiedNotice (declaration : String) (received : Tick) : Access :=
  .assessed ⟨declaration,key.tenant,⟨tick (day 2026 6 26),received,.yes,.yes⟩,.yes⟩
private def announcement : HeatAnnouncement :=
  ⟨heat,announcementId,key.landlord,key.tenant,form,⟨.yes,.yes,.yes,.yes,.yes⟩,
    some (certifiedNotice announcementId lastNotice),.yes⟩
private def lateAnnouncement : HeatAnnouncement :=
  {announcement with access := some (certifiedNotice announcementId firstTooLate)}
private def incompleteAnnouncement : HeatAnnouncement :=
  {announcement with contents := {announcement.contents with comparableCostsAndCalculation := .no}}

private def corrected : HeatingObjectionStart :=
  ⟨heat,"Abrechnung K54 für Wärmelieferkosten",dateOccurrence "Abrechnung wird Sonia mitgeteilt" (day 2027 3 19),
    some (dateOccurrence "Rechtlich anforderungsgerechte Mitteilung wird Sonia nachgereicht" (day 2027 5 20)),.yes,.yes,.yes⟩

private def federal : HeatRegulationReview := ⟨"Fiktiver Ausschnitt einer Wärmelieferverordnung",.federalGovernment,.both,.yes,.yes,.yes⟩
private def restriction : HeatClause := ⟨key,"Bezeichnete Abweichung zur Wärmekostenumlage",evaluation,.yes,.yes⟩

private def businessKey : LeaseRef := ⟨"Gewerbemietvertrag U92","Werkstatt mit zentraler Wärmeversorgung","Vermieter Neil","Mieterin Sonia"⟩
private def business : LeaseContext := {lease with key := businessKey,kind := .nonResidentialRooms}
private def businessHeat : HeatRef := {heat with lease := businessKey}
private def businessChange : HeatTransition :=
  {change with ref := businessHeat,lease := business,route := .correspondingNonResidentialRooms .yes}
private def businessSupply : HeatCostReview := ⟨businessChange,{network with supply := businessHeat},none,none,
  {comparator with supply := businessHeat}⟩
private def contractedOut : HeatCostReview :=
  {businessSupply with transition := {businessChange with statutoryRegimeGovernsThisChange := .no}}

private def supports (branches : List (Branch String)) (id : String) : Bool :=
  ((branches.find? (·.id == "556c-" ++ id)).map (·.supported)).getD false
private def refutes (branches : List (Branch String)) (id : String) : Bool :=
  ((branches.find? (·.id == "556c-" ++ id)).map (·.guard.established false)).getD false
private def unresolved (branches : List (Branch String)) (id : String) : Bool :=
  (branches.find? (·.id == "556c-" ++ id)).isSome && !supports branches id && !refutes branches id

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

theorem improvedNewInstallationOrNetworkAndComparableCostsAreIndependent :
    let charged := "tenant-bears-costs-of-the-qualifying-heat-supply"
    let priceIncrease := "cost-increase-prevents-this-statutory-transfer"
    let tooExpensive : HeatCostReview := {newSupply with comparison := {comparator with proposedDeliveryCents := .found 120001}}
    let comparedDifferent : HeatCostReview := {tooExpensive with comparison :=
      {tooExpensive.comparison with determinedComparablyForTheSameHeatAndBuilding := .no}}
    let unchangedEfficiency : HeatCostReview := {newSupply with ordinary := {newInstallation with deliveryIncreasesEnergyEfficiency := .no}}
    supports newSupply.findings charged = true ∧
    supports ({newSupply with ordinary := network} : HeatCostReview).findings charged = true ∧
    refutes tooExpensive.findings charged = true ∧ supports tooExpensive.findings priceIncrease = true ∧
    unresolved comparedDifferent.findings charged = true ∧ unresolved comparedDifferent.findings priceIncrease = true ∧
    unresolved unchangedEfficiency.findings charged = true := by decide

theorem operationsAlternativeStartsAtEightyAndDoesNotRemoveCostLimit :
    let charged := "tenant-bears-costs-of-the-qualifying-heat-supply"
    let canImprove := "improved-operations-route-is-available"
    let low : HeatCostReview := {operatingSupply with existingPlant := some {existing with usefulDeliveredEnergy := .found 79999}}
    let noMeasure : HeatCostReview := {operatingSupply with existingPlant := some {existing with comparisonEnergyInput := .unknown}}
    let overCost : HeatCostReview := {operatingSupply with comparison := {comparator with proposedDeliveryCents := .found 120001}}
    let notImproved : HeatCostReview := {operatingSupply with operations := some {operations with operationsImprovedForThisPlant := .no}}
    supports operatingSupply.findings canImprove = true ∧ supports operatingSupply.findings charged = true ∧
    refutes low.findings canImprove = true ∧ refutes low.findings charged = true ∧
    unresolved noMeasure.findings canImprove = true ∧ unresolved noMeasure.findings charged = true ∧
    supports overCost.findings canImprove = true ∧ refutes overCost.findings charged = true ∧
    supports notImproved.findings canImprove = true ∧ refutes notImproved.findings charged = true := by decide

theorem announcementNeedsActualNoticeWithContentAndDoesNotReplaceTheCostConditions :
    let obligation := "landlord-must-announce-in-text-form-three-months-in-advance"
    let proper := "specific-heat-announcement-satisfies-the-required-advance-notice"
    let withNoReceipt := {announcement with access := none}
    let foreign := {announcement with access := some (certifiedNotice "Zugang zu anderer Erklärung" lastNotice)}
    let oral := {announcement with document := {form with readable := .no}}
    supports (announcementFindings announcement schedule change) obligation = true ∧
    supports (announcementFindings announcement schedule change) proper = true ∧
    refutes (announcementFindings lateAnnouncement schedule change) proper = true ∧
    refutes (announcementFindings incompleteAnnouncement schedule change) proper = true ∧
    refutes (announcementFindings oral schedule change) proper = true ∧
    unresolved (announcementFindings withNoReceipt schedule change) proper = true ∧
    unresolved (announcementFindings foreign schedule change) proper = true ∧
    supports newSupply.findings "tenant-bears-costs-of-the-qualifying-heat-supply" = true := by decide

theorem missingNoticeDelaysEarliestObjectionStartForTheHeatingAccount :
    let noCure := {corrected with properCorrectiveNotice := none}
    let cureBeforeBill := {corrected with properCorrectiveNotice := some (dateOccurrence "Mitteilung vorher" (day 2027 2 14))}
    corrected.earliestPermittedStart change = some (tick (day 2027 5 20)) ∧
    noCure.earliestPermittedStart change = none ∧
    cureBeforeBill.earliestPermittedStart change = some (tick (day 2027 3 19)) ∧
    ({corrected with supply := {heat with id := "Andere Umstellung"}} : HeatingObjectionStart).earliestPermittedStart change = none := by decide

theorem delegationAndThreeInterestGroupsAndResidentialProtectionRemainDistinct :
    let authority := "federal-government-may-regulate-these-subjects-without-bundesrat-consent"
    let consideration := "appropriate-regard-for-all-three-groups-is-established"
    let ignoredSupplier := ({federal with supplierInterestsAppropriatelyConsidered := .no} : HeatRegulationReview)
    let stateGovernment := ({federal with issuer := .landGovernment} : HeatRegulationReview)
    let changed := "tenant-bears-costs-of-the-qualifying-heat-supply"
    supports federal.findings authority = true ∧ supports ignoredSupplier.findings authority = true ∧
    supports federal.findings consideration = true ∧ refutes ignoredSupplier.findings consideration = true ∧
    refutes stateGovernment.findings authority = true ∧
    supports businessSupply.findings changed = true ∧ refutes contractedOut.findings changed = true ∧
    (restriction.ineffectiveness change).supported = true ∧
    (({restriction with lease := businessKey} : HeatClause).ineffectiveness businessChange).guard.established false = true := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"LH-" ++ id,description,rows,some evaluation,[],[]⟩

private def heatingCase (id description : String) (data : HeatCostReview) : PackageCase :=
  demo id description data.findings

private def noticeCase (id description : String) (n : HeatAnnouncement) : PackageCase :=
  demo id description (announcementFindings n schedule change)

def cases : List PackageCase := [
  heatingCase "NEUE-ANLAGE-KOSTENGLEICH" "Der Vermieter hat das Gebäude bisher selbst mit Wärme versorgt. Die neue vom Wärmelieferanten errichtete Anlage verbessert die Effizienz. Für dieselbe Wärmemenge betragen beide rechtlich ermittelten Vergleichsbeträge 1.200 EUR." newSupply,
  heatingCase "WAERMENETZ-KOSTENGLEICH" "Das gewerbliche Wärmenetz liefert effizienter. Die im selben Umfang verglichenen Kosten bleiben gleich." {newSupply with ordinary := network},
  heatingCase "EIN-CENT-MEHR" "Die qualifizierte effizientere Lieferung kostet im richtigen Vergleich 1.200,01 EUR. Die bisherige Eigenversorgung kostete im gleichen Umfang 1.200 EUR." {newSupply with comparison := {comparator with proposedDeliveryCents := .found 120001}},
  heatingCase "KOSTEN-NICHT-VERGLEICHBAR" "Die zwei Kostenbeträge beruhen auf einer unterschiedlichen Wärmemenge und sind als rechtlich nicht vergleichbar festgestellt." {newSupply with comparison := {comparator with proposedDeliveryCents := .found 120001,determinedComparablyForTheSameHeatAndBuilding := .no}},
  heatingCase "BETRIEBSFUEHRUNG-GENAU-80" "Der für die bestehende Anlage vor Umstellung festgestellte Jahresnutzungsgrad beträgt genau 80 Prozent. Der Lieferant verbessert nachweislich deren Betriebsführung und die Kosten bleiben gleich." operatingSupply,
  heatingCase "BETRIEBSFUEHRUNG-UNTER-80" "Für die bestehende Anlage sind 79.999 Einheiten Nutzenergie bei 100.000 Einheiten Bezugsenergie festgestellt. Die anderen Effizienzwege greifen in diesem Fall ausdrücklich nicht." {operatingSupply with existingPlant := some {existing with usefulDeliveredEnergy := .found 79999}},
  heatingCase "BETRIEBSFUEHRUNG-ENERGIEMENGE-OFFEN" "Für die vorhandene Anlage fehlt noch die rechtlich einschlägige Bezugsenergie. Die Betriebsführung ist verbessert und die Kosten sind vergleichbar." {operatingSupply with existingPlant := some {existing with comparisonEnergyInput := .unknown}},
  heatingCase "BETRIEBSFUEHRUNG-MIT-MEHRKOSTEN" "80 Prozent Jahresnutzungsgrad und verbesserte Betriebsführung sind belegt. Die vergleichbaren Wärmelieferkosten überschreiten die bisherige Eigenversorgung um einen Cent." {operatingSupply with comparison := {comparator with proposedDeliveryCents := .found 120001}},
  heatingCase "GEWERBERAUM-ENTSPRECHEND" "Eine Mietwerkstatt wechselt von der Eigenversorgung auf rechtlich qualifizierte Wärmelieferung aus einem effizienteren Wärmenetz. Der Kostenvergleich ist neutral. Die Regel gilt hier entsprechend § 578 Abs. 2 Satz 2." businessSupply,
  heatingCase "GEWERBERAUM-ZULAESSIG-ABWEICHEND" "Die sonst entsprechend erfasste Gewerberaummiete enthält nach rechtlicher Prüfung eine konkret wirksam abweichende Abrede zur Umstellung." contractedOut,
  noticeCase "ANKUENDIGUNG-RECHTZEITIG" "Die als vollständig qualifizierte Ankündigung geht Sonia in Textform mit gesetzlichem Vorlauf zu. Der für diesen Fall rechtlich bestimmte letzte Zugang liegt vor der geplanten Umstellung." announcement,
  noticeCase "ANKUENDIGUNG-ZU-SPAET" "Die im Übrigen belegte Textformankündigung geht Sonia erst nach der rechtlich bestimmten Grenze für den erforderlichen Vorlauf zu." lateAnnouncement,
  noticeCase "ANKUENDIGUNG-OHNE-KOSTENVERGLEICH" "Die rechtzeitige Textformankündigung enthält ausdrücklich keine rechtlich hinreichenden Angaben zum Kostenvergleich und zu dessen Grundlagen." incompleteAnnouncement,
  noticeCase "ANKUENDIGUNG-ZUGANG-OFFEN" "Das Dokument und sein Inhalt sind belegt. Der rechtlich maßgebliche Zugang der Ankündigung beim Mieter ist offen." {announcement with access := none},
  demo "EINWENDUNGSFRIST-NACH-NACHHOLUNG" "Die Abrechnung geht Sonia am 19. März zu. Erst am 20. Mai erhält sie die rechtlich anforderungsgerechte Mitteilung zur zuvor unzureichend angekündigten Umstellung. Die Wärme-Einwendungsfrist kann deshalb frühestens am 20. Mai beginnen." [corrected.finding change],
  demo "EINWENDUNGSFRIST-NACHHOLUNG-OFFEN" "Die Abrechnung ist zugegangen, die ursprünglich unzureichende Ankündigung festgestellt. Eine rechtlich hinreichende nachgeholte Mitteilung ist noch offen." [({corrected with properCorrectiveNotice := none} : HeatingObjectionStart).finding change],
  demo "BUNDESVERORDNUNG-DREI-INTERESSEN" "Eine fiktive Vorschrift der Bundesregierung regelt Wärmelieferverträge bei der Umstellung und die Umstellungsankündigung. Die Belange aller drei gesetzlich genannten Gruppen sind als angemessen berücksichtigt eingeordnet." federal.findings,
  demo "BUNDESVERORDNUNG-LIEFERANTENINTERESSE" "Die gleiche fiktive Vorschrift fällt sachlich unter die Ermächtigung. Bei der fachlichen Beurteilung bleiben die Lieferanteninteressen ausdrücklich unangemessen berücksichtigt." ({federal with supplierInterestsAppropriatelyConsidered := .no} : HeatRegulationReview).findings,
  demo "LANDESVERORDNUNG" "Eine hypothetische Landesregierung stützt die Vorschrift über die Umstellung und deren Ankündigung auf § 556c Abs. 3 Satz 1." ({federal with issuer := .landGovernment} : HeatRegulationReview).findings,
  demo "NACHTEILIGE-KLAUSEL-WOHNRAUM" "Eine vereinbarte Klausel weicht in diesem Wohnraummietverhältnis zulasten der Mieterin vom Schutz nach § 556c ab." [restriction.ineffectiveness change],
  demo "KLAUSEL-GEWERBERAUM" "Die Vereinbarung betrifft einen Gewerberaummietvertrag und die entsprechende Anknüpfung nach § 578 Abs. 2 Satz 2. Die Unwirksamkeit nach § 556c Abs. 4 wird für diesen Fall geprüft." [({restriction with lease := businessKey} : HeatClause).ineffectiveness businessChange]
]

end Examples

def package : Package := ⟨"lease-heat-supply-change", "Umstellung auf gewerbliche Wärmelieferung § 556c BGB", Examples.cases⟩

end GermanLegalLean.BGB.LeaseHeatSupplyChange
