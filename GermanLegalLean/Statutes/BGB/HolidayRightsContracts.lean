import GermanLegalLean.Statutes.BGB.ConsumerContractScope
import GermanLegalLean.Statutes.BGB.PurchaseDefectRemediesAndLimitation

namespace GermanLegalLean.BGB.HolidayRightsContracts

open PurchaseDefectRemediesAndLimitation (DatedOccurrence)

abbrev timeshareSource := "bgb.481.1.1.paid-repeated-overnight-use"
abbrev durationSource := "bgb.481.1.2.all-contractual-renewal-options"
abbrev titleSource := "bgb.481.2.1.different-forms-of-legal-entitlement"
abbrev choiceSource := "bgb.481.2.2.choice-from-housing-stock"
abbrev buildingPartSource := "bgb.481.3.1.parts-of-a-residential-building"
abbrev movableSource := "bgb.481.3.1.movable-overnight-accommodation-and-its-parts"
abbrev holidaySource := "bgb.481a.1.long-term-holiday-benefits-for-aggregate-price"
abbrev holidayDurationSource := "bgb.481a.2.contractual-renewal-rule-applies"
abbrev mediationSource := "bgb.481b.1.1.paid-introduction-or-mediation-of-holiday-rights"
abbrev exchangeSource := "bgb.481b.2.1.paid-introduction-or-mediation-for-individual-rights"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def unresolved (source label : String) : Guard := premise source label .unknown
private def finding (id : String) (sources : List String) (subject outcome : String) (guard : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, guard, none⟩

inductive Family where
  | timeshare | longTermHolidayProduct | mediation | exchangeSystem
  deriving Repr, BEq

def Family.source : Family → String
  | .timeshare => timeshareSource
  | .longTermHolidayProduct => holidaySource
  | .mediation => mediationSource
  | .exchangeSystem => exchangeSource

def Family.isProduct : Family → Bool
  | .timeshare | .longTermHolidayProduct => true
  | .mediation | .exchangeSystem => false

def Family.label : Family → String
  | .timeshare => "Teilzeit-Wohnrechtevertrag"
  | .longTermHolidayProduct => "Vertrag über ein langfristiges Urlaubsprodukt"
  | .mediation => "Vermittlungsvertrag"
  | .exchangeSystem => "Tauschsystemvertrag"

structure ContractContext where
  contract : ConsumerContractScope.Contract
  asOf : Tick
  legalReferenceDate : Option DatedOccurrence := none
  deriving Repr

def ContractContext.scope (c : ContractContext) : Guard :=
  let transaction : ConsumerContractScope.Facts := { asOf := c.asOf, contract := c.contract }
  .all [transaction.base, transaction.roles]

def ContractContext.calendar (c : ContractContext) (source : String) : Guard :=
  match c.legalReferenceDate with
  | some day => .all [
      day.scope c.asOf "Kalendertag des zum Vertragsschluss oder zur Vertragsanbahnung gehörigen Prüfereignisses" source,
      .check "Kalenderzuordnung und diese Vertragsakte bezeichnen denselben Bezugspunkt"
        (day.occurrence.atTime == c.contract.atTime)]
  | none => unresolved source "Rechtlich erheblicher Kalendertag des Abschlusses oder der Vertragsanbahnung"

def ContractContext.current (c : ContractContext) (family : Family) : Guard :=
  let source := family.source
  .all [c.calendar source, match c.legalReferenceDate with
    | some day =>
      let transition := Std.Time.PlainDate.ofYearMonthDayClip 2011 2 23
      .check "Maßgebliches Ereignis am oder nach dem 23. Februar 2011 nach Art. 229 § 25 EGBGB"
        ((compare transition day.calendar.day).isLE)
    | none => unresolved source "Maßgebliches Datum nach Art. 229 § 25 EGBGB"]

def ContractContext.closed (c : ContractContext) (source : String) : Guard :=
  let transaction : ConsumerContractScope.Facts := { asOf := c.asOf, contract := c.contract }
  .all [transaction.closed, premise source "Der bezeichnete Vertrag ist im Übrigen wirksam" c.contract.otherwiseEffective]

inductive PeriodMeasure where
  | legalMonths (count : Nat) (measuredForThisPeriod : Evidence)
  | calendar (first last : Deadlines.Date) (basis : Deadlines.StartBasis) (qualifiedDates : Evidence)
  | unknown | disputed
  deriving Repr

def PeriodMeasure.exceedsYear (d : PeriodMeasure) (source : String) : Guard :=
  match d with
  | .legalMonths count .yes => .check "Rechtlich gemessene Vertragsdauer überschreitet zwölf Monate" (12 < count)
  | .calendar first last basis .yes =>
    match (Deadlines.evaluate .statute (.period first basis (.years 1) .other)).lastDay? with
    | some through => .all [.check "Rechtlicher Beginn liegt vor oder auf dem bezeichneten letzten Vertragstag" (compare first last).isLE,
        .check s!"Letzter Tag liegt nach dem Einjahresgrenzwert {Deadlines.dateText through}" (compare through last).isLT]
    | none => unresolved source "Rechtlich maßgeblicher Einjahresgrenzwert der Vertragsdauer"
  | .legalMonths _ .disputed | .calendar _ _ _ .disputed | .disputed =>
      premise source "Rechtlich vergleichbare Vertragsdauer oder Zählweise ist streitig" .disputed
  | _ => unresolved source "Rechtlich vergleichbare Vertragsdauer oder ihre Kalenderzuordnung fehlt"

structure RenewalPath where
  contract : String
  id : String
  resultingDuration : PeriodMeasure
  possibleUnderThisContract : Evidence := .unknown
  deriving Repr

def RenewalPath.exceedsYear (p : RenewalPath) (c : ContractContext) (source : String) : Guard :=
  .all [.check "Möglicher Verlängerungspfad gehört genau zum bezeichneten Vertrag" (!p.id.isEmpty && p.contract == c.contract.id),
    premise source "Dieser vollständige Verlängerungspfad ist nach dem Vertrag tatsächlich möglich" p.possibleUnderThisContract,
    p.resultingDuration.exceedsYear source]

structure ContractDuration where
  initial : PeriodMeasure
  renewalPaths : List RenewalPath := []
  legallyRelevantOptionsComplete : Evidence := .unknown
  deriving Repr

def ContractDuration.pathExceedsYear (d : ContractDuration) (c : ContractContext) (source : String) : Guard :=
  let paths := d.renewalPaths.filter (·.contract == c.contract.id)
  .any (paths.map (fun path =>
    if (paths.filter (·.id == path.id)).length == 1 then path.exceedsYear c source
    else premise source "Mehrere Einträge zu demselben Verlängerungspfad bedürfen des Abgleichs" .disputed))

def ContractDuration.exceedsYear (d : ContractDuration) (c : ContractContext) (source : String) : Guard :=
  .any [d.initial.exceedsYear source, d.pathExceedsYear c source,
    premise source "Andere vertraglich vorgesehene Verlängerungsmöglichkeiten sind noch offen"
      (match d.legallyRelevantOptionsComplete with | .yes => .no | .disputed => .disputed | _ => .unknown)]

inductive Acquisition where
  | granted (legallyConveyed : Evidence)
  | promised (bindingObligationInThisContract : Evidence)
  | outside | unknown | disputed
  deriving Repr

def Acquisition.qualifies (mode : Acquisition) (source : String) : Guard := match mode with
  | .granted state => premise source "Das bezeichnete Recht wird rechtlich verschafft" state
  | .promised state => premise source "Verschaffung genau dieses Rechts wird als Vertragsinhalt zugesagt" state
  | .outside => .bottom
  | .unknown => unresolved source "Verschaffung oder verbindliches Verschaffungsversprechen für das konkrete Recht"
  | .disputed => premise source "Verschaffung oder Verpflichtung zur Verschaffung ist streitig" .disputed

structure AggregatePrice where
  contract : String
  consumer : String
  paidAsOverallConsideration : Evidence := .unknown
  deriving Repr

def AggregatePrice.qualifies (price : AggregatePrice) (c : ContractContext) (source : String) : Guard :=
  .all [.check "Die vereinbarte Gesamtpreisleistung betrifft diesen Vertrag und seinen Verbraucher"
      (price.contract == c.contract.id && price.consumer == c.contract.customer),
    premise source "Das Recht wird nach dem konkreten Vertragsinhalt gegen Zahlung eines Gesamtpreises eingeräumt"
      price.paidAsOverallConsideration]

inductive TitleMode where
  | inRem | otherRight | associationMembership (association : String) | companyInterest (company : String)
  | unknown | disputed
  deriving Repr

def TitleMode.identified : TitleMode → Guard
  | .inRem | .otherRight => .top
  | .associationMembership club => .check "Verein, über dessen Mitgliedschaft das Nutzungsrecht eingeräumt wird, ist bezeichnet" !club.isEmpty
  | .companyInterest company => .check "Gesellschaft, über deren Anteil das Nutzungsrecht eingeräumt wird, ist bezeichnet" !company.isEmpty
  | .unknown => unresolved titleSource "Dingliches oder anderes Recht einschließlich Recht über einen Anteil oder eine Mitgliedschaft"
  | .disputed => premise titleSource "Die rechtliche Form der eingeräumten Position ist streitig" .disputed

inductive Accommodation where
  | building (id : String) (residential : Evidence)
  | partOfBuilding (building part : String) (residential : Evidence)
  | movable (id : String) (intendedForOvernightStays : Evidence)
  | partOfMovable (whole part : String) (intendedForOvernightStays : Evidence)
  | outside | unknown | disputed
  deriving Repr

def Accommodation.qualifies : Accommodation → Guard
  | .building id residential => .all [.check "Wohngebäude ist konkret bezeichnet" !id.isEmpty,
      premise timeshareSource "Bezeichnetes Gebäude ist als Wohngebäude einzuordnen" residential]
  | .partOfBuilding structureId partId residential => .all [
      .check "Wohngebäude und dazugehöriger Teil sind konkret bezeichnet" (!structureId.isEmpty && !partId.isEmpty && structureId != partId),
      premise buildingPartSource "Der betroffene Gebäudeteil gehört zu diesem Wohngebäude" residential]
  | .movable id intended => .all [.check "Die bewegliche Sache ist konkret bezeichnet" !id.isEmpty,
      premise movableSource "Diese bewegliche Sache ist als Unterkunft für Übernachtungen gedacht" intended]
  | .partOfMovable whole part intended => .all [
      .check "Bewegliche Übernachtungsunterkunft und dazugehöriger Teil sind bezeichnet" (!whole.isEmpty && !part.isEmpty && whole != part),
      premise movableSource "Der bewegliche Gegenstand ist als Übernachtungsunterkunft gedacht und der Teil gehört dazu" intended]
  | .outside => .bottom
  | .unknown => unresolved timeshareSource "Wohngebäude, Gebäudeteil oder gleichgestellte bewegliche Übernachtungsunterkunft"
  | .disputed => premise timeshareSource "Eignung und Zuordnung der Unterkunft ist streitig" .disputed

structure HousingPool where
  contract : String
  id : String
  accommodationOptions : List Accommodation
  actualRightToSelectFromTheseOptions : Evidence := .unknown
  deriving Repr

def HousingPool.qualifies (pool : HousingPool) (c : ContractContext) : Guard :=
  .all [.check "Der maßgebliche Wohnbestand ist diesem Vertrag zugeordnet und bezeichnet"
      (pool.contract == c.contract.id && !pool.id.isEmpty),
    premise choiceSource "Das bezeichnete Recht umfasst vertraglich die Wahl einer geeigneten Unterkunft aus diesem Bestand"
      pool.actualRightToSelectFromTheseOptions,
    if pool.accommodationOptions.isEmpty then unresolved choiceSource "Beurteilte Unterkunft des bezeichneten Wohnbestands"
    else .all (pool.accommodationOptions.map Accommodation.qualifies)]

inductive DwellingTarget where
  | direct (accommodation : Accommodation)
  | choice (housing : HousingPool)
  | unknown | disputed
  deriving Repr

def DwellingTarget.scope (object : DwellingTarget) (c : ContractContext) : Guard := match object with
  | .direct accommodation => accommodation.qualifies
  | .choice housing => housing.qualifies c
  | .unknown => unresolved timeshareSource "Bestimmte Unterkunft oder Wahlrecht aus einem Unterkunftsbestand"
  | .disputed => premise timeshareSource "Nutzungsgegenstand ist streitig" .disputed

inductive BookingSpan where
  | specified | determinable (legallyResolvable : Evidence) | unlimitedWithoutPeriod | unknown | disputed
  deriving Repr

def BookingSpan.qualifies : BookingSpan → Guard
  | .specified => .top
  | .determinable e => premise timeshareSource "Konkrete Nutzungszeiträume sind rechtlich bestimmbar" e
  | .unlimitedWithoutPeriod => .bottom
  | .unknown => unresolved timeshareSource "Nutzung wird für bestimmte oder zu bestimmende Zeiträume eingeräumt"
  | .disputed => premise timeshareSource "Bestimmtheit oder Bestimmbarkeit der Nutzungszeiträume ist streitig" .disputed

structure TimeshareTerms where
  price : AggregatePrice
  grant : Acquisition
  duration : ContractDuration
  dwelling : DwellingTarget
  title : TitleMode := .unknown
  conveyedThisLegalUseRight : Evidence := .unknown
  repeatedlyUsable : Evidence := .unknown
  useForOvernightStays : Evidence := .unknown
  period : BookingSpan := .unknown
  deriving Repr

def TimeshareTerms.scope (t : TimeshareTerms) (c : ContractContext) : Guard :=
  .all [t.price.qualifies c timeshareSource, t.grant.qualifies timeshareSource, t.duration.exceedsYear c durationSource,
    t.dwelling.scope c, premise timeshareSource "Zur genau bezeichneten Unterkunft ist ein rechtlich eingeräumtes Nutzungsrecht festgestellt"
      t.conveyedThisLegalUseRight,
    premise timeshareSource "Nutzungsrecht sieht mehrere Nutzungen im Vertragszeitraum vor" t.repeatedlyUsable,
    premise timeshareSource "Ausübung dieses Nutzungsrechts umfasst Übernachtungszwecke" t.useForOvernightStays,
    t.period.qualifies]

inductive AdvantageKind where
  | priceDiscount | otherBenefit | outside | unknown | disputed
  deriving Repr

structure HolidayAdvantage where
  id : String
  nature : AdvantageKind
  accommodation : String
  relatesToThisAccommodation : Evidence := .unknown
  protectedRightToAcquireIt : Evidence := .unknown
  acquiringBenefitsIsMainPurpose : Evidence := .unknown
  deriving Repr

def HolidayAdvantage.qualifies (a : HolidayAdvantage) : Guard := .all [
  .check "Vorteil und die zugehörige Unterkunft sind konkret bezeichnet" (!a.id.isEmpty && !a.accommodation.isEmpty),
  (match a.nature with
   | .priceDiscount | .otherBenefit => .top
   | .outside => .bottom
   | .unknown => unresolved holidaySource "Einordnung als Preisnachlass oder sonstige Vergünstigung"
   | .disputed => premise holidaySource "Einordnung des Vorteils ist streitig" .disputed),
  premise holidaySource "Vergünstigung bezieht sich auf die konkret bezeichnete Unterkunft" a.relatesToThisAccommodation,
  premise holidaySource "Verbraucher erlangt ein Recht, diese Vergünstigung zu erwerben" a.protectedRightToAcquireIt,
  premise holidaySource "Erwerb von Unterkunftsvorteilen ist ein Hauptzweck des entgeltlichen Vertrags" a.acquiringBenefitsIsMainPurpose]

structure HolidayProductTerms where
  price : AggregatePrice
  grant : Acquisition
  duration : ContractDuration
  advantage : HolidayAdvantage
  deriving Repr

def HolidayProductTerms.scope (t : HolidayProductTerms) (c : ContractContext) : Guard :=
  .all [t.price.qualifies c holidaySource,t.grant.qualifies holidaySource,
    t.duration.exceedsYear c holidayDurationSource,t.advantage.qualifies]

inductive BrokeragePurpose where
  | proveOpportunity (isLegallyEnoughForThisIntendedContract : Evidence)
  | negotiateContract (isLegallyBrokerageForThisIntendedContract : Evidence)
  | outside | unknown | disputed
  deriving Repr

def BrokeragePurpose.qualifies (s : BrokeragePurpose) (source : String) : Guard := match s with
  | .proveOpportunity enough => premise source "Entgelt wird für den Nachweis der Gelegenheit zum bezeichneten Abschluss zugesagt" enough
  | .negotiateContract enough => premise source "Entgelt wird für die Vermittlung des bezeichneten Vertrags zugesagt" enough
  | .outside => .bottom
  | .unknown => unresolved source "Geschuldeter Nachweis der Abschlussgelegenheit oder Vermittlung eines Vertrags"
  | .disputed => premise source "Rechtlich erheblicher Nachweis oder Vermittlungsdienst ist streitig" .disputed

inductive ProductOrigin where
  | named (family : Family) (legallyIdentified : Evidence)
  | outside | unknown | disputed
  deriving Repr

def ProductOrigin.qualifies (kind : ProductOrigin) (source : String) : Guard := match kind with
  | .named family identified => .all [.check "Rechte stammen aus Teilzeit-Wohnrecht oder langfristigem Urlaubsprodukt" family.isProduct,
      premise source "Herkunft dieser Rechte aus dem bezeichneten Verbrauchervertrag ist rechtlich bestimmt" identified]
  | .outside => .bottom
  | .unknown => unresolved source "Gesetzlicher Ursprung der vermittelten Rechte"
  | .disputed => premise source "Ursprung der vermittelten Rechte ist streitig" .disputed

inductive RightsExtent where
  | contractualPosition (legallyActsOnTheContractRights : Evidence)
  | individualRights (ids : List String) (legallyIdentifiedAsThoseRights : Evidence)
  | other | unknown | disputed
  deriving Repr

def RightsExtent.qualifies (extent : RightsExtent) (family : Family) : Guard :=
  let source := family.source
  match extent with
  | .contractualPosition legallyQualified => .all [
      .check "Beabsichtigter Vertrag erfasst die Position aus dem bezeichneten Ausgangsvertrag" (family == .mediation),
      premise source "Der geplante Erwerb oder die Veräußerung betrifft die Verbraucherposition aus diesem Vertrag" legallyQualified]
  | .individualRights ids determined => .all [
      .check "Beabsichtigter Erwerb, Verkauf oder Tausch betrifft bezeichnete einzelne Rechte"
        (!family.isProduct && !ids.isEmpty && ids.all (!·.isEmpty)),
      premise source "Gerade diese einzelnen Rechte sind dem bezeichneten Verbraucher und Ausgangsvertrag zugeordnet" determined]
  | .other => .bottom
  | .unknown => unresolved source "Sachlicher Umfang der betroffenen Verbraucherrechte"
  | .disputed => premise source "Sachlicher Umfang der betreffenden Rechte ist streitig" .disputed

inductive ProposedDisposition where
  | acquire (legallySoIntended : Evidence)
  | dispose (legallySoIntended : Evidence)
  | exchange (legallySoIntended : Evidence)
  | outside | unknown | disputed
  deriving Repr

def ProposedDisposition.qualifies (operation : ProposedDisposition) (family : Family) : Guard :=
  let source := family.source
  match operation with
  | .acquire identified => premise source "Betroffene Rechte sollen durch das vermittelte Geschäft erworben werden" identified
  | .dispose identified => premise source "Betroffene Rechte sollen durch das vermittelte Geschäft veräußert werden" identified
  | .exchange identified => .all [.check "Die konkret bezeichneten einzelnen Rechte sind Gegenstand des vorgesehenen Tauschs"
      (family == .exchangeSystem), premise source "Der bezeichnete Tausch ist als Ziel des Vertrags bestimmt" identified]
  | .outside => .bottom
  | .unknown => unresolved source "Beabsichtigter Erwerb, beabsichtigte Veräußerung oder im Tauschsystem geplanter Tausch"
  | .disputed => premise source "Ziel des vorgesehenen Geschäfts über die Rechte ist streitig" .disputed

structure TargetTransaction where
  proposed : String
  productContract : String
  consumer : String
  origin : ProductOrigin
  extent : RightsExtent
  operation : ProposedDisposition
  deriving Repr

def TargetTransaction.scope (t : TargetTransaction) (context : ContractContext) (family : Family) : Guard :=
  .all [.check "Geplantes Geschäft und Ausgangsvertrag sind diesem Verbraucher zugeordnet"
      (!t.proposed.isEmpty && !t.productContract.isEmpty && t.consumer == context.contract.customer &&
        t.proposed != context.contract.id && t.productContract != context.contract.id),
    t.origin.qualifies family.source, t.extent.qualifies family, t.operation.qualifies family]

structure BrokingTerms where
  intermediaryContract : String
  agreement : TargetTransaction
  service : BrokeragePurpose
  remunerationPromisedForThisService : Evidence := .unknown
  deriving Repr

def BrokingTerms.scope (t : BrokingTerms) (c : ContractContext) (family : Family) : Guard :=
  .all [.check "Bezeichneter Nachweis oder Vermittlung gehört zu diesem Vertrag mit Unternehmer und Verbraucher"
      (t.intermediaryContract == c.contract.id && !family.isProduct),
    t.agreement.scope c family, t.service.qualifies family.source,
    premise family.source "Verbraucher verspricht dem Unternehmer Entgelt gerade für seinen bezeichneten Nachweis oder seine Vermittlung"
      t.remunerationPromisedForThisService]

inductive Terms where
  | timeshare (terms : TimeshareTerms)
  | longTermHolidayProduct (terms : HolidayProductTerms)
  | dealingWithRights (terms : BrokingTerms)
  | outside | unknown | disputed
  deriving Repr

def Terms.scope (t : Terms) (c : ContractContext) (family : Family) : Guard := match t with
  | .timeshare terms => .all [.check "Nutzungsgewährung wird als Teilzeit-Wohnrecht geprüft" (family == .timeshare), terms.scope c]
  | .longTermHolidayProduct terms => .all [.check "Preisnachlass oder Vergünstigung wird für das langfristige Urlaubsprodukt geprüft"
      (family == .longTermHolidayProduct), terms.scope c]
  | .dealingWithRights terms => terms.scope c family
  | .outside => .bottom
  | .unknown => unresolved family.source "Vertragliche Leistung für den bezeichneten Geschäftstyp"
  | .disputed => premise family.source "Aussagen zum erfassten Vertragstyp widersprechen einander" .disputed

structure Facts where
  context : ContractContext
  obligation : String
  terms : Terms
  deriving Repr

def Facts.offered (f : Facts) (family : Family) : Guard :=
  .all [f.context.scope, f.context.current family,
    .check "Die betrachtete vertragliche oder vorvertraglich bezeichnete Hauptpflicht ist benannt" !f.obligation.isEmpty,
    f.terms.scope f.context family]

def Facts.concluded (f : Facts) (family : Family) : Guard :=
  .all [f.offered family, f.context.closed family.source]

def Family.id : Family → String
  | .timeshare => "timeshare"
  | .longTermHolidayProduct => "long-term-holiday-product"
  | .mediation => "mediation"
  | .exchangeSystem => "exchange-system"

private def supplement (f : Facts) (family : Family) (extra : Guard) : Guard :=
  .all [f.offered family, extra]

def Facts.rules (f : Facts) : List (Branch String) :=
  let subject := f.context.contract.id ++ ", " ++ f.obligation
  let timeshareRules (t : TimeshareTerms) := [
    finding "timeshare-renewal-option-counts" [durationSource] subject
      "Ein berücksichtigter vertraglich vorgesehener Verlängerungspfad lässt die maßgebliche Vertragsdauer ein Jahr überschreiten"
      (supplement f .timeshare (t.duration.pathExceedsYear f.context durationSource)),
    finding "form-of-timeshare-right-established" [titleSource] subject
      "Die Rechtsform des Nutzungsrechts oder der benannte Weg über Mitgliedschaft oder Gesellschaftsanteil ist bestimmt"
      (supplement f .timeshare t.title.identified),
    finding "designation-of-timeshare-housing-by-choice" [choiceSource] subject
      "Das Recht enthält die Wahl einer zur Übernachtung nutzbaren Unterkunft aus dem bezeichneten Bestand"
      (supplement f .timeshare (match t.dwelling with
       | .choice pool => pool.qualifies f.context
       | .direct _ => .bottom
       | .unknown => unresolved choiceSource "Wahlrecht aus einem Unterkunftsbestand"
       | .disputed => premise choiceSource "Wahlrecht aus dem Bestand ist streitig" .disputed)),
    finding "part-of-building-equals-a-residential-building" [buildingPartSource] subject
      "Der bezeichnete Teil eines Wohngebäudes kann selbst Gegenstand des Nutzungsrechts sein"
      (supplement f .timeshare (match t.dwelling with
        | .direct part@(.partOfBuilding ..) => part.qualifies
        | _ => .bottom)),
    finding "movable-overnight-accommodation-equals-a-residential-building" [movableSource] subject
      "Die bezeichnete bewegliche Übernachtungsunterkunft oder ihr entsprechend bestimmter Teil ist gleichgestellt"
      (supplement f .timeshare (match t.dwelling with
        | .direct part@(.movable ..) | .direct part@(.partOfMovable ..) => part.qualifies
        | _ => .bottom))]
  [Family.timeshare, .longTermHolidayProduct, .mediation, .exchangeSystem].flatMap (fun family => [
    finding ("offered-" ++ family.id) [family.source] subject
      ("Der konkret vorgesehene Vertragsinhalt entspricht dem gesetzlichen Typ " ++ family.label)
      (f.offered family),
    finding ("concluded-" ++ family.id) [family.source] subject
      ("Belegter Abschluss eines wirksamen Vertrags des Typs " ++ family.label)
      (f.concluded family)]) ++
  match f.terms with
  | .timeshare t => timeshareRules t
  | .longTermHolidayProduct t => [
      finding "holiday-product-renewal-option-counts" [holidayDurationSource] subject
        "Ein berücksichtigter vertraglich vorgesehener Verlängerungspfad lässt die maßgebliche Laufzeit des Urlaubsprodukts ein Jahr überschreiten"
        (supplement f .longTermHolidayProduct (t.duration.pathExceedsYear f.context holidayDurationSource))]
  | _ => []

private def status (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no else
    if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

namespace Examples

set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

private def day := Std.Time.PlainDate.ofYearMonthDayClip

private def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (dom : Std.Time.Day.Ordinal) (name : String) : DatedOccurrence :=
  let stamp : AvoidanceGrounds.Moment := ⟨day year month dom, 0⟩
  ⟨⟨name, stamp.tick?.getD 0, .yes⟩, stamp, .yes⟩

private def sale := dated 2026 10 5 "Vertrag über Freizeitunterkunft"
private def valuation := dated 2026 10 25 "Stand der rechtlichen Prüfung"
private def customer := "Lia"
private def trader := "Ferienbetrieb H"
private def contract := "Vertrag F-9"
private def recordAt (effective : DatedOccurrence) (concluded : Evidence := .yes)
    (valid : Evidence := .yes) : ContractContext :=
  ⟨⟨contract, customer, trader, effective.occurrence.atTime, concluded, valid, .given .yes, .given .yes, .yes⟩,
    valuation.occurrence.atTime, some effective⟩
private def context := recordAt sale
private def completeDuration (months : Nat) : ContractDuration := ⟨.legalMonths months .yes,[],.yes⟩
private def renewable (months : Nat) (path : RenewalPath) (restComplete : Evidence := .yes) : ContractDuration :=
  ⟨.legalMonths months .yes,[path],restComplete⟩
private def renewal : RenewalPath := ⟨contract,"Gesetzlich beurteilte Verlängerungsoption",.legalMonths 16 .yes,.yes⟩
private def price : AggregatePrice := ⟨contract, customer, .yes⟩
private def residence : Accommodation := .building "Feriengebäude Sunne" .yes
private def lodging : TimeshareTerms := {
  price, grant := .promised .yes, duration := completeDuration 18, dwelling := .direct residence,
  title := .otherRight, conveyedThisLegalUseRight := .yes, repeatedlyUsable := .yes, useForOvernightStays := .yes,
  period := .specified }
private def timeRight (t : TimeshareTerms := lodging) (c : ContractContext := context) : Facts :=
  ⟨c,"Übernachtungsrecht zu mehreren Wochen",.timeshare t⟩
private def exactYear := timeRight { lodging with duration := completeDuration 12 }
private def alreadyGranted := timeRight { lodging with grant := .granted .yes, title := .inRem }
private def grantUncertain := timeRight { lodging with grant := .unknown }
private def pricedForSomeoneElse := timeRight { lodging with price := { price with consumer := "Anderer Verbraucher" } }
private def complimentary := timeRight { lodging with price := { price with paidAsOverallConsideration := .no } }
private def oneVisit := timeRight { lodging with repeatedlyUsable := .no }
private def repeatedDayVisits := timeRight { lodging with useForOvernightStays := .no }
private def determinedLater := timeRight { lodging with period := .determinable .yes }
private def schedulingOpen := timeRight { lodging with period := .determinable .unknown }
private def noSpecifiedPeriod := timeRight { lodging with period := .unlimitedWithoutPeriod }
private def club := timeRight { lodging with title := .associationMembership "Verein der Feriengäste" }
private def corporate := timeRight { lodging with title := .companyInterest "Ferien GmbH" }
private def mereShare := timeRight { lodging with title := .companyInterest "Ferien GmbH", conveyedThisLegalUseRight := .no }
private def uncertainTitle := timeRight { lodging with title := .unknown }
private def throughPool : HousingPool := ⟨contract,"Zugeordneter Bestand südlicher Wohngebäude",
  [residence, .building "Feriengebäude Berg" .yes],.yes⟩
private def housingChoice := timeRight { lodging with dwelling := .choice throughPool }
private def foreignPool := timeRight { lodging with dwelling := .choice { throughPool with contract := "Fremder Vertrag" } }
private def partBuilding := timeRight { lodging with dwelling := .direct (.partOfBuilding "Feriengebäude Sunne" "Appartement 3" .yes) }
private def wholeMoveable := timeRight { lodging with dwelling := .direct (.movable "Caravan an der Küste" .yes) }
private def mobilePart := timeRight { lodging with dwelling := .direct (.partOfMovable "Übernachtungsschiff Maré" "Kabine 4" .yes) }
private def dayBoat := timeRight { lodging with dwelling := .direct (.movable "Ausflugskatamaran ohne Übernachtung" .no) }
private def renewed := timeRight { lodging with duration := renewable 10 renewal }
private def knownEnough := timeRight { lodging with duration := renewable 10 renewal .unknown }
private def completeButTooShort := timeRight { lodging with duration := renewable 10 { renewal with resultingDuration := .legalMonths 12 .yes } }
private def foreignExtension := timeRight { lodging with duration := renewable 10 { renewal with contract := "Anderer Vertrag" } }
private def extensionUncertain := timeRight { lodging with duration := renewable 10 { renewal with possibleUnderThisContract := .unknown } }
private def completenessOpen := timeRight { lodging with duration := { (completeDuration 10) with legallyRelevantOptionsComplete := .unknown } }
private def competingShortOptions : ContractDuration := ⟨.legalMonths 9 .yes,[
  { renewal with id := "Alternative A", resultingDuration := .legalMonths 12 .yes },
  { renewal with id := "Alternative B", resultingDuration := .legalMonths 12 .yes }],.yes⟩
private def twoShortPaths := timeRight { lodging with duration := competingShortOptions }
private def contradictoryPaths := timeRight { lodging with duration := ⟨.legalMonths 10 .yes,
  [renewal,{ renewal with resultingDuration := .legalMonths 11 .yes }],.yes⟩ }
private def exactCalendar := timeRight { lodging with duration := ⟨.calendar (day 2026 10 5) (day 2027 10 4) .dayStart .yes, [], .yes⟩ }
private def beyondCalendar := timeRight { lodging with duration := ⟨.calendar (day 2026 10 5) (day 2027 10 5) .dayStart .yes, [], .yes⟩ }
private def offerOnly := timeRight lodging (recordAt sale .no .unknown)
private def offerOpen := timeRight lodging (recordAt sale .unknown .unknown)
private def offerNotEffective := timeRight lodging (recordAt sale .yes .no)
private def oldTimeshare := timeRight lodging (recordAt (dated 2011 2 22 "Historischer Vertrag vor der Reform"))
private def currentFromBoundary := timeRight lodging (recordAt (dated 2011 2 23 "Vertrag am Beginn der neuen Fassung"))
private def missingDate := timeRight lodging { context with legalReferenceDate := none }
private def mismatchedDate := timeRight lodging { context with legalReferenceDate := some (dated 2026 10 9 "Anderer Vertragszeitpunkt") }
private def notConsumer := timeRight lodging { context with contract := { context.contract with customerStatus := .given .no } }

private def discount : HolidayAdvantage := ⟨"Zugang zu vergünstigten Übernachtungstarifen",.priceDiscount,"Partnerräume Küste",.yes,.yes,.yes⟩
private def holiday : HolidayProductTerms := ⟨price,.promised .yes,completeDuration 36,discount⟩
private def product (t : HolidayProductTerms := holiday) (c : ContractContext := context) : Facts :=
  ⟨c,"Recht zum Erwerb von Unterkunftsvorteilen",.longTermHolidayProduct t⟩
private def nonPriceAdvantage := product { holiday with advantage := { discount with id := "Kostenlose Angebotsstufe pro Unterkunft", nature := .otherBenefit } }
private def onlyLeisureBenefit := product { holiday with advantage := { discount with relatesToThisAccommodation := .no } }
private def noLegalAdvantage := product { holiday with advantage := { discount with protectedRightToAcquireIt := .no } }
private def incidentalAdvantage := product { holiday with advantage := { discount with acquiringBenefitsIsMainPurpose := .no } }
private def mainPurposeUnresolved := product { holiday with advantage := { discount with acquiringBenefitsIsMainPurpose := .unknown } }
private def insufficientProductDuration := product { holiday with duration := completeDuration 12 }
private def renewedProduct := product { holiday with duration := renewable 8 renewal }
private def freeHoliday := product { holiday with price := { price with paidAsOverallConsideration := .no } }
private def oldHoliday := product holiday (recordAt (dated 2011 2 22 "Historischer Urlaubsproduktvertrag"))

private def target : TargetTransaction := ⟨"Vorgesehene Übertragung der Rechtsposition", "Ausgangsvertrag Wohnrecht 12",
  customer,.named .timeshare .yes,.contractualPosition .yes,.dispose .yes⟩
private def seeking : BrokingTerms := ⟨contract,target,.proveOpportunity .yes,.yes⟩
private def broker (t : BrokingTerms := seeking) (c : ContractContext := context) : Facts :=
  ⟨c,"Entgelt für Nachweis oder Vermittlung",.dealingWithRights t⟩
private def brokerAcquire := broker { seeking with
  service := .negotiateContract .yes
  agreement := { target with origin := .named .longTermHolidayProduct .yes, operation := .acquire .yes } }
private def noBrokerFee := broker { seeking with remunerationPromisedForThisService := .no }
private def wrongService := broker { seeking with service := .outside }
private def brokerageForDifferentConsumer := broker { seeking with agreement := { target with consumer := "Matthis" } }
private def wrongProductRights := broker { seeking with agreement := { target with origin := .named .exchangeSystem .yes } }
private def unknownProductRights := broker { seeking with agreement := { target with origin := .unknown } }
private def beforeBrokerAgreement := broker seeking (recordAt sale .no .unknown)
private def oldBroker := broker seeking (recordAt (dated 2011 2 22 "Historischer Vermittlungsvertrag"))
private def individual : TargetTransaction := { target with
  extent := .individualRights ["Nutzung für bezeichnete Woche", "Nutzung des Ersatzappartements"] .yes
  operation := .exchange .yes }
private def individualExchange := broker { seeking with agreement := individual }
private def individualAcquisition := broker { seeking with service := .negotiateContract .yes, agreement := { individual with
  origin := .named .longTermHolidayProduct .yes, operation := .acquire .yes } }
private def individualSale := broker { seeking with agreement := { individual with operation := .dispose .yes } }
private def unspecifiedIndividual := broker { seeking with agreement := { individual with extent := .individualRights [] .yes } }
private def unrelatedExchange := broker { seeking with agreement := { individual with origin := .outside } }
private def proposedActUnknown := broker { seeking with agreement := { individual with operation := .unknown } }
private def entirePositionExchange := broker { seeking with agreement := { target with operation := .exchange .yes } }
private def oldExchange := broker { seeking with agreement := individual } (recordAt (dated 2011 2 22 "Historischer Tauschsystemvertrag"))

private def offered (f : Facts) (family : Family := .timeshare) : Evidence := status (f.offered family)
private def concluded (f : Facts) (family : Family := .timeshare) : Evidence := status (f.concluded family)
private def derived (f : Facts) (id : String) : Option Evidence := (f.rules.find? (·.id == id)).map (fun r => status r.guard)

theorem paid_promise_and_provision_both_fit_the_timeshare_type :
    concluded (timeRight lodging) = .yes ∧ concluded alreadyGranted = .yes ∧ concluded grantUncertain = .unknown ∧
    concluded pricedForSomeoneElse = .no ∧ concluded complimentary = .no := by decide

theorem more_than_a_year_is_not_the_same_as_a_year :
    concluded exactYear = .no ∧ concluded exactCalendar = .no ∧ concluded beyondCalendar = .yes ∧
    concluded insufficientProductDuration .longTermHolidayProduct = .no := by decide

theorem contractual_renewal_paths_are_considered_without_adding_incompatible_options :
    concluded renewed = .yes ∧ derived renewed "timeshare-renewal-option-counts" = some .yes ∧
    concluded knownEnough = .yes ∧ concluded completeButTooShort = .no ∧ concluded twoShortPaths = .no ∧
    concluded foreignExtension = .no ∧ concluded extensionUncertain = .unknown ∧ concluded completenessOpen = .unknown ∧
    concluded contradictoryPaths = .disputed ∧ concluded renewedProduct .longTermHolidayProduct = .yes := by decide

theorem repeated_overnight_use_and_booking_period_are_independent :
    concluded oneVisit = .no ∧ concluded repeatedDayVisits = .no ∧ concluded determinedLater = .yes ∧
    concluded schedulingOpen = .unknown ∧ concluded noSpecifiedPeriod = .no := by decide

theorem different_titles_may_supply_a_right_but_a_share_alone_does_not :
    derived alreadyGranted "form-of-timeshare-right-established" = some .yes ∧
    derived (timeRight lodging) "form-of-timeshare-right-established" = some .yes ∧
    derived club "form-of-timeshare-right-established" = some .yes ∧ derived corporate "form-of-timeshare-right-established" = some .yes ∧
    concluded mereShare = .no ∧ concluded uncertainTitle = .yes ∧ derived uncertainTitle "form-of-timeshare-right-established" = some .unknown := by decide

theorem the_accommodation_and_right_to_select_it_are_bound_to_this_contract :
    concluded housingChoice = .yes ∧ derived housingChoice "designation-of-timeshare-housing-by-choice" = some .yes ∧
    concluded foreignPool = .no ∧ derived partBuilding "part-of-building-equals-a-residential-building" = some .yes ∧
    derived wholeMoveable "movable-overnight-accommodation-equals-a-residential-building" = some .yes ∧
    derived mobilePart "movable-overnight-accommodation-equals-a-residential-building" = some .yes ∧ concluded dayBoat = .no := by decide

theorem offer_classification_does_not_assume_contract_conclusion :
    offered offerOnly = .yes ∧ concluded offerOnly = .no ∧
    offered offerOpen = .yes ∧ concluded offerOpen = .unknown ∧
    offered offerNotEffective = .yes ∧ concluded offerNotEffective = .no ∧ concluded notConsumer = .no := by decide

theorem statute_transition_uses_the_matching_calendar_reference :
    concluded oldTimeshare = .no ∧ concluded currentFromBoundary = .yes ∧ concluded missingDate = .unknown ∧ concluded mismatchedDate = .no ∧
    concluded oldHoliday .longTermHolidayProduct = .no ∧ concluded oldBroker .mediation = .no ∧ concluded oldExchange .exchangeSystem = .no := by decide

theorem long_term_holiday_product_may_supply_different_accommodation_benefits :
    concluded (product holiday) .longTermHolidayProduct = .yes ∧ concluded (product holiday) .timeshare = .no ∧
    concluded nonPriceAdvantage .longTermHolidayProduct = .yes ∧ concluded onlyLeisureBenefit .longTermHolidayProduct = .no ∧
    concluded noLegalAdvantage .longTermHolidayProduct = .no ∧ concluded freeHoliday .longTermHolidayProduct = .no ∧
    concluded incidentalAdvantage .longTermHolidayProduct = .no ∧ concluded mainPurposeUnresolved .longTermHolidayProduct = .unknown := by decide

theorem mediation_is_paid_work_for_an_intended_transfer_of_the_consumers_legal_position :
    concluded (broker seeking) .mediation = .yes ∧ concluded brokerAcquire .mediation = .yes ∧
    concluded noBrokerFee .mediation = .no ∧ concluded wrongService .mediation = .no ∧
    concluded brokerageForDifferentConsumer .mediation = .no ∧ concluded wrongProductRights .mediation = .no ∧
    concluded unknownProductRights .mediation = .unknown ∧ offered beforeBrokerAgreement .mediation = .yes ∧
    concluded beforeBrokerAgreement .mediation = .no := by decide

theorem exchange_system_includes_other_transactions_for_individually_identified_rights :
    concluded individualExchange .exchangeSystem = .yes ∧ concluded individualExchange .mediation = .no ∧
    concluded individualAcquisition .exchangeSystem = .yes ∧ concluded individualSale .exchangeSystem = .yes ∧
    concluded unspecifiedIndividual .exchangeSystem = .no ∧ concluded unrelatedExchange .exchangeSystem = .no ∧
    concluded proposedActUnknown .exchangeSystem = .unknown ∧ concluded entirePositionExchange .exchangeSystem = .no ∧
    concluded individualAcquisition .mediation = .yes ∧ concluded individualSale .mediation = .yes := by decide

private def demo (id description : String) (data : Facts) : PackageCase := {
  id := "FERIEN-" ++ id, description, findings := data.rules, asOf := some data.context.asOf,
  issues := ["Geprüft wird die konkret bezeichnete Hauptleistung samt Rechtsform und Zeitbezug. Belehrung, Form, Widerruf, Anzahlungen und Rechtsfolgen nach §§ 482 ff. bleiben eigenständige Prüfaufträge."] }

def cases : List PackageCase := [
  demo "TIMESHARE-PROMISED" "Ein Unternehmer verspricht der Verbraucherin gegen einen Gesamtpreis ein 18-monatiges Wohnrecht für mehrere konkret bezeichnete Übernachtungszeiträume." (timeRight lodging),
  demo "TIMESHARE-GRANTED" "Dingliches Übernachtungsrecht wurde im bezeichneten Verbrauchergeschäft bereits verschafft." alreadyGranted,
  demo "TIMESHARE-GRANT-OPEN" "Ob die Wohnbefugnis verschafft oder verbindlich versprochen wurde, bleibt offen." grantUncertain,
  demo "TIMESHARE-FOREIGN-PRICE" "Der Gesamtpreis ist einer anderen Person zugeordnet." pricedForSomeoneElse,
  demo "TIMESHARE-UNPAID-CONSIDERATION" "Die Wohnung steht gerade ohne vereinbarten Gesamtpreis zur Verfügung." complimentary,
  demo "TIMESHARE-ONE-VISIT" "Die Nutzungsbefugnis läuft länger als ein Jahr, umfasst aber nur einen durchgehenden Besuch." oneVisit,
  demo "TIMESHARE-DAY-USE" "Mehrere Nutzungen sind vereinbart, ausschließlich zur Tagesnutzung." repeatedDayVisits,
  demo "TIMESHARE-DETERMINABLE-PERIODS" "Die Vertragsbedingungen machen die konkreten Zeitabschnitte später verbindlich bestimmbar." determinedLater,
  demo "TIMESHARE-DETERMINABILITY-OPEN" "Ob einzelne Nutzungszeiträume rechtlich bestimmbar ausgewiesen wurden, ist offen." schedulingOpen,
  demo "TIMESHARE-NO-PERIODS" "Der Inhalt des Rechts lässt keinen bestimmten oder bestimmbaren Nutzungszeitraum zu." noSpecifiedPeriod,
  demo "TIMESHARE-CLUB-MEMBERSHIP" "Mitgliedschaft im benannten Verein verschafft die konkret beschriebenen Übernachtungsrechte." club,
  demo "TIMESHARE-COMPANY-SHARE" "Das Übernachtungsrecht wird durch einen Anteil an der bezeichneten Gesellschaft eingeräumt." corporate,
  demo "TIMESHARE-BARE-COMPANY-SHARE" "Der Anteil gewährt keinerlei Nutzungsrecht für eine Unterkunft." mereShare,
  demo "TIMESHARE-TITLE-OPEN" "Rechtlich eingeräumte Übernachtungsnutzung steht fest. Die Rechtsform des Rechts ist offen." uncertainTitle,
  demo "TIMESHARE-SELECT-FROM-POOL" "Die Verbraucherin darf eine aus den bezeichneten Wohnunterkünften auswählen." housingChoice,
  demo "TIMESHARE-OTHER-POOL" "Der Pool ist dem Vertrag einer anderen Kundschaft zugewiesen." foreignPool,
  demo "TIMESHARE-PART-OF-BUILDING" "Ein konkret bestimmtes Appartement ist Teil eines Wohngebäudes." partBuilding,
  demo "TIMESHARE-MOVABLE-ACCOMMODATION" "Bezeichneter Caravan ist als Übernachtungsunterkunft gedacht." wholeMoveable,
  demo "TIMESHARE-PART-OF-MOVABLE" "Bestimmte Kabine gehört zu einem beweglichen Schiff, das zur Übernachtung bestimmt ist." mobilePart,
  demo "TIMESHARE-DAY-BOAT" "Die Sache ist ein Boot, das ausdrücklich nur Tagesausflügen und keinen Übernachtungen dient." dayBoat,
  demo "TIMESHARE-EXACTLY-YEAR" "Vertrag ist auf genau ein Jahr ohne weitere Daueroption geschlossen." exactYear,
  demo "TIMESHARE-RENEWAL" "Nach zehn Monaten Grunddauer kann ein vertraglich vorgesehener, noch ungenutzter Pfad eine Gesamtdauer von sechzehn Monaten eröffnen." renewed,
  demo "TIMESHARE-KNOWN-ENOUGH" "Weitere Optionen sind nicht abschließend ermittelt. Ein bestehender Pfad von über einem Jahr ist belegt." knownEnough,
  demo "TIMESHARE-RENEWAL-EXACTLY-YEAR" "Auch mit der einzigen möglichen Verlängerung beträgt die Gesamtdauer genau ein Jahr." completeButTooShort,
  demo "TIMESHARE-RENEWAL-OF-OTHER-CONTRACT" "Der potenziell lange Pfad gehört ausschließlich einem anderen Geschäft. Weitere Optionen sind hier ausgeschlossen." foreignExtension,
  demo "TIMESHARE-RENEWAL-UNRESOLVED" "Der lange Pfad ist beschrieben. Ob er rechtlich vorgesehen ist, bleibt offen." extensionUncertain,
  demo "TIMESHARE-OPTIONS-OPEN" "Die zehnmonatige Grunddauer ist klar. Weitere Verlängerungsoptionen können noch nicht abschließend beurteilt werden." completenessOpen,
  demo "TIMESHARE-INCOMPATIBLE-SHORT-PATHS" "Vertrag erlaubt zwei alternative Verlängerungen jeweils auf insgesamt zwölf Monate. Sie sind nicht miteinander kombinierbar." twoShortPaths,
  demo "TIMESHARE-OPTION-EVIDENCE-DISPUTED" "Zur selben Verlängerungsoption sind widersprüchliche Enddauern angegeben." contradictoryPaths,
  demo "TIMESHARE-CALENDAR-EXACT" "Bei am Tagesanfang beginnendem Vertrag läuft genau ein Jahr bis zum vorausgehenden Kalendertag des Jahrestags." exactCalendar,
  demo "TIMESHARE-CALENDAR-LONGER" "Die Vertragslaufzeit reicht einen Tag über den festgestellten kalenderrechtlichen Grenzwert." beyondCalendar,
  demo "TIMESHARE-OFFER-ONLY" "Derselbe qualifizierte Typ ist konkret vorgesehen, der Vertrag ist noch nicht geschlossen." offerOnly,
  demo "TIMESHARE-CONCLUSION-OPEN" "Der Vertragsinhalt steht fest. Ob der Abschluss bereits erfolgt ist, bleibt offen." offerOpen,
  demo "TIMESHARE-CONCLUDED-BUT-INEFFECTIVE" "Der Vertragsinhalt gehört zum Typ. Eine selbstständige Wirksamkeitsvoraussetzung ist ausdrücklich nicht erfüllt." offerNotEffective,
  demo "TIMESHARE-OLD-REGIME" "Vertrag vor dem 23. Februar 2011. Die neue Fassung wird auf diesen Fall nicht übertragen." oldTimeshare,
  demo "TIMESHARE-AT-TRANSITION" "Der ordnungsgemäß zugeordnete Vertragsabschluss liegt genau am 23. Februar 2011." currentFromBoundary,
  demo "TIMESHARE-LEGAL-DATE-OPEN" "Der rechtlich maßgebliche Abschluss- oder Verhandlungstag wurde nicht bestimmt." missingDate,
  demo "TIMESHARE-LEGAL-DATE-WRONG-EVENT" "Der eingereichte Kalenderzeitpunkt gehört nicht zum Bezugspunkt des Vertrags." mismatchedDate,
  demo "TIMESHARE-OTHER-ROLE" "Die Rolle der Vertragspartnerin als Verbraucherin ist im bezeichneten Vertrag ausdrücklich verneint." notConsumer,
  demo "PRODUCT-ROOM-DISCOUNT" "Für einen Gesamtpreis erhält die Verbraucherin über drei Jahre das Recht, vergünstigte Unterkunftstarife zu erwerben." (product holiday),
  demo "PRODUCT-OTHER-ACCOMMODATION-BENEFIT" "Vergünstigung an der bezeichneten Unterkunft wird als anderer Vorteil neben einem Preisnachlass eingeräumt." nonPriceAdvantage,
  demo "PRODUCT-LEISURE-UNRELATED" "Ein Freizeitvorteil hat keinen Zusammenhang mit der vermittelten Unterkunft." onlyLeisureBenefit,
  demo "PRODUCT-NO-ACQUISITION-RIGHT" "Die Werbung nennt Vorteile, der Verbraucher erwirbt kein Recht darauf." noLegalAdvantage,
  demo "PRODUCT-ONLY-ANCILLARY-BENEFIT" "Bei einem anderen Hauptvertrag fällt ein Unterkunftsvorteil als Nebenleistung an. Sein Erwerb ist kein Hauptzweck." incidentalAdvantage,
  demo "PRODUCT-PURPOSE-OPEN" "Gewährte Unterkunftsvorteile stehen fest. Ihre Bedeutung als Hauptzweck der Vereinbarung ist noch offen." mainPurposeUnresolved,
  demo "PRODUCT-EXACTLY-YEAR" "Der Urlaubsproduktvertrag endet ohne Verlängerung nach genau einem Jahr." insufficientProductDuration,
  demo "PRODUCT-RENEWAL" "Ein vertraglich möglicher Pfad lässt auch beim langfristigen Urlaubsprodukt ein Jahr überschreiten." renewedProduct,
  demo "PRODUCT-WITHOUT-PRICE" "Die Vorteile werden ohne erforderliche Gesamtpreiszusage angeboten." freeHoliday,
  demo "PRODUCT-OLD-REGIME" "Das Urlaubsprodukt wurde vor dem Zeitpunkt der Ausweitung des Teilzeit-Wohnrechteregimes vereinbart." oldHoliday,
  demo "MEDIATION-OPPORTUNITY-TO-SELL" "Entgeltzusage für den Nachweis der Gelegenheit, die Verbraucherposition aus Teilzeit-Wohnrecht zu veräußern." (broker seeking),
  demo "MEDIATION-CONTRACT-TO-ACQUIRE" "Entgeltzusage für die Vermittlung des Erwerbs der Position aus einem langfristigen Urlaubsprodukt." brokerAcquire,
  demo "MEDIATION-NO-REMUNERATION" "Für den bezeichneten Nachweis ist keine Entgeltzusage abgegeben." noBrokerFee,
  demo "MEDIATION-OTHER-SERVICE" "Vereinbart ist allein allgemeine Sachberatung ohne Nachweis einer Gelegenheit oder Vermittlung eines Vertrags." wrongService,
  demo "MEDIATION-DIFFERENT-CONSUMER" "Das beabsichtigte Geschäft betrifft die Rechte einer anderen Verbraucherin." brokerageForDifferentConsumer,
  demo "MEDIATION-OTHER-ORIGIN" "Rechte stammen allein aus einem anderen Modell als aus Wohnrecht oder langfristigem Urlaubsprodukt." wrongProductRights,
  demo "MEDIATION-ORIGIN-OPEN" "Zu welchem Ausgangsgeschäft die Rechte gehören, ist ungeklärt." unknownProductRights,
  demo "MEDIATION-MARKETING" "Das vorgesehene entgeltliche Vermittlungsgeschäft erfüllt die Merkmale, ist aber noch nicht abgeschlossen." beforeBrokerAgreement,
  demo "MEDIATION-OLD-REGIME" "Das ausdrücklich bezeichnete Vermittlungsgeschäft wurde vor der Reform abgeschlossen." oldBroker,
  demo "EXCHANGE-OF-INDIVIDUAL-RIGHTS" "Entgelt ist für den Nachweis der Gelegenheit zum Tausch einzelner konkret zugeordneter Nutzungsrechte versprochen." individualExchange,
  demo "EXCHANGE-INDIVIDUAL-PURCHASE" "Im entgeltlichen Vermittlungsgeschäft sollen einzelne Rechte aus einem langfristigen Urlaubsprodukt erworben werden. Beide Vertragstypen werden geprüft." individualAcquisition,
  demo "EXCHANGE-INDIVIDUAL-SALE" "Entgeltzusage betrifft den Nachweis einer Gelegenheit zur Veräußerung der einzelnen Rechte. Beide Vertragstypen werden geprüft." individualSale,
  demo "EXCHANGE-RIGHTS-UNSPECIFIED" "Die einzeln betroffenen Rechte sind nicht tatsächlich bezeichnet." unspecifiedIndividual,
  demo "EXCHANGE-OTHER-ORIGIN" "Der Umtausch betrifft einen nicht erfassten Ausgangsvertrag." unrelatedExchange,
  demo "EXCHANGE-OPERATION-OPEN" "Ob Tausch, Erwerb oder Veräußerung vorgesehen ist, bleibt ungeklärt." proposedActUnknown,
  demo "EXCHANGE-WHOLE-POSITION" "Die Abrede betrifft den Tausch einer gesamten Vertragsposition ohne Bezug zu einzelnen Rechten." entirePositionExchange,
  demo "EXCHANGE-OLD-REGIME" "Tauschsystemvertrag wurde vor dem 23. Februar 2011 abgeschlossen." oldExchange]

end Examples

def package : Package := ⟨"holiday-rights-contracts", "Vertragstypen für Teilzeit-Wohnrechte und langfristige Urlaubsprodukte nach §§ 481–481b BGB", Examples.cases⟩

end GermanLegalLean.BGB.HolidayRightsContracts
