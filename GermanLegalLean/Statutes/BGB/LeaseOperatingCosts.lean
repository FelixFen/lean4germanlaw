import GermanLegalLean.Statutes.BGB.ResidentialLeaseScope
import GermanLegalLean.Statutes.BGB.AssignmentDebtorProtection

namespace GermanLegalLean.BGB.LeaseOperatingCosts

open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev transferSource := "bgb.556.1.1.agreement-may-transfer-operating-costs"
abbrev definitionSource := "bgb.556.1.2.recurring-costs-from-ownership-or-ordinary-use"
abbrev catalogueSource := "bgb.556.1.3.operating-cost-regulation-continues-in-force"
abbrev delegationSource := "bgb.556.1.4.federal-ordinance-power-without-bundesrat-consent"
abbrev billingModeSource := "bgb.556.2.1.flat-rate-or-advance-subject-to-other-provisions"
abbrev adequateAdvanceSource := "bgb.556.2.2.agreed-advance-must-be-reasonable"
abbrev economicalFiberSource := "bgb.556.3a.1.fiber-charge-only-for-economical-implementation"
abbrev comparedOffersSource := "bgb.556.3a.2.expensive-fiber-project-requires-offers-and-selection"
abbrev tenantProtectionSource := "bgb.556.5.1.adverse-deviation-from-listed-provisions-is-ineffective"

def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
def gap (src label : String) : Guard := fact src label .unknown

def incompatibleEvidence (first second : Evidence) : Bool :=
  (first == .yes && second == .no) || (first == .no && second == .yes)

def emit (id : String) (refs : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"556-" ++ id, refs, subject, outcome, g, if g.established then time else none⟩

def observed (e : Occurrence) (time : Tick) (src label : String) : Guard :=
  match e.established with
  | .yes => if e.name.isEmpty then gap src (label ++ " · Ereignisbezeichnung") else e.observed time label [src]
  | x => fact src label x

def residentialContract (l : LeaseContext) (t : Tick) (src : String) : Guard :=
  .all [l.residential src, match l.formation.established with
    | .yes => l.contract t src
    | x => fact src "Maßgeblicher Abschluss des bezeichneten Mietvertrags" x]

structure CostRef where
  lease : LeaseRef
  id : String
  deriving Repr, BEq

def CostRef.context (r : CostRef) (l : LeaseContext) (t : Tick) (src : String) : Guard :=
  if r.lease != l.key || r.id.isEmpty then gap src "Die Kostenposition ist genau diesem Mietvertrag zugeordnet"
  else residentialContract l t src

inductive CostCause where
  | propertyRight (ownerOrHolder : String) (legallyCausedByOwnershipOrHeritableBuildingRight : Evidence)
  | intendedUse (ownerOrHolder : String) (asset : String) (legallyCausedByIntendedUse : Evidence)
  | anotherCause (outsideBothStatutoryCauses : Evidence)
  | unknown | disputed
  deriving Repr

structure OperatingCostReview where
  cost : CostRef
  assessedAt : Tick
  cause : CostCause
  legallyIncurredByOwnerOrLeaseholdHolder : Evidence := .unknown
  legallyRecurring : Evidence := .unknown
  deriving Repr

def OperatingCostReview.meetsStatutoryDefinition (r : OperatingCostReview) (l : LeaseContext) : Guard :=
  let src := definitionSource
  let cause := match r.cause with
    | .propertyRight person qualifies => .all [.check "Eigentümer oder Erbbauberechtigter ist bezeichnet" !person.isEmpty,
        fact src "Gerade das Eigentum oder Erbbaurecht an dem Grundstück verursacht diese Kosten" qualifies]
    | .intendedUse person property qualifies => .all [
        .check "Kostenträger und betreffende Anlage oder Sache sind bezeichnet" (!person.isEmpty && !property.isEmpty),
        fact src "Der bestimmungsmäßige Gebrauch der zugeordneten Sache verursacht genau diese Kosten" qualifies]
    | .anotherCause .yes => .bottom
    | .anotherCause .disputed | .disputed => fact src "Grund der Entstehung der Kosten ist streitig" .disputed
    | .anotherCause _ | .unknown => gap src "Eigentum, Erbbaurecht oder bestimmungsmäßiger Gebrauch als rechtliche Kostenursache"
  .all [r.cost.context l r.assessedAt src,cause,
    fact src "Die Kosten entstehen gerade dem Eigentümer oder Erbbauberechtigten" r.legallyIncurredByOwnerOrLeaseholdHolder,
    fact src "Die Kosten entstehen nach rechtlicher Einordnung laufend" r.legallyRecurring]

inductive RegulationIdentity where
  | betrKV20031125 | differentRegulation | unknown | disputed
  deriving Repr

def continuedCatalogueRule (regulation : RegulationIdentity) : Branch String :=
  let src := catalogueSource
  let guard := match regulation with
    | .betrKV20031125 => Guard.top
    | .differentRegulation => Guard.bottom
    | .unknown => gap src "Identität der fortgeltenden Betriebskostenverordnung vom 25. November 2003"
    | .disputed => fact src "Identität der bezeichneten Verordnung ist streitig" .disputed
  emit "betrkv-list-continues-to-apply" [src] "Betriebskostenverordnung"
    "Die Betriebskostenverordnung vom 25. November 2003 gilt für die Aufstellung der Betriebskosten fort." guard

inductive CataloguePlacement where
  | listed (numberInSection2 : Nat) (legallyInThatCategory : Evidence)
  | administration (legallyExcludedAsAdministration : Evidence)
  | maintenanceOrRepair (legallyExcludedAsMaintenanceOrRepair : Evidence)
  | unknown | disputed
  deriving Repr

structure CatalogueReview where
  cost : CostRef
  assessedAt : Tick
  regulation : RegulationIdentity
  placement : CataloguePlacement
  deriving Repr

def CatalogueReview.classifies (c : CatalogueReview) (r : OperatingCostReview) : Guard :=
  let src := catalogueSource
  if c.cost != r.cost || c.assessedAt != r.assessedAt then gap src "BetrKV-Bewertung für genau diese Kostenposition"
  else .all [(continuedCatalogueRule c.regulation).guard,
    match c.placement with
    | .listed number e => .all [.check "Betriebskostenposition ist einer Nummer 1 bis 17 in § 2 BetrKV zugeordnet"
        (1 ≤ number && number ≤ 17), fact src "Voraussetzungen der bezeichneten Betriebskostenposition einschließlich ihrer Einschränkungen sind erfüllt" e]
    | .administration .yes | .maintenanceOrRepair .yes => .bottom
    | .administration .disputed | .maintenanceOrRepair .disputed | .disputed => fact src "Einordnung nach BetrKV ist streitig" .disputed
    | _ => gap src "Beurteilung der konkreten Position anhand § 1 und § 2 BetrKV"]

structure AllocationAgreement where
  cost : CostRef
  assessedAt : Tick
  clause : String
  legalAgreementToChargeThisCost : Evidence := .unknown
  deriving Repr

def AllocationAgreement.qualifies (a : AllocationAgreement) (r : OperatingCostReview) : Guard :=
  let src := transferSource
  if a.cost != r.cost || a.assessedAt != r.assessedAt || a.clause.isEmpty then
    gap src "Umlageabrede für genau diese Kostenposition in diesem Mietvertrag"
  else fact src "Die Vertragsparteien haben die Belastung des Mieters mit genau dieser Kostenposition vereinbart"
    a.legalAgreementToChargeThisCost

def operatingCostRules (r : OperatingCostReview) (l : LeaseContext) (a : AllocationAgreement)
    (catalogue : CatalogueReview) : List (Branch String) :=
  let context := r.cost.context l r.assessedAt transferSource
  let definition := r.meetsStatutoryDefinition l
  let subject := l.key.subject ++ " · " ++ r.cost.id
  [emit "parties-may-agree-to-transfer-operating-costs" [transferSource] l.key.subject
      "Die Vertragsparteien können die Kostenübernahme durch den Mieter für Betriebskosten vereinbaren." context,
   emit "item-meets-operating-cost-definition" [definitionSource] subject
      "Die Kostenposition erfüllt die Merkmale der gesetzlichen Betriebskostendefinition." definition (some r.assessedAt),
   emit "operating-cost-allocation-agreement-covers-this-item" [transferSource,definitionSource,catalogueSource] subject
      "Für die nach BetrKV eingeordnete Betriebskostenposition trägt die bezeichnete Umlageabrede die Belastung dem Grunde nach."
      (.all [context,definition,catalogue.classifies r,a.qualifies r]) (some r.assessedAt)]

inductive OrdinanceIssuer where
  | federalGovernment | landGovernment | otherBody | unknown | disputed
  deriving Repr

inductive OrdinanceSubject where
  | listOfOperatingCosts | other | unknown | disputed
  deriving Repr

def delegationRule (issuer : OrdinanceIssuer) (subject : OrdinanceSubject) : Branch String :=
  let src := delegationSource
  let body := match issuer with
    | .federalGovernment => Guard.top
    | .landGovernment | .otherBody => Guard.bottom
    | .unknown => gap src "Einordnung des verordnungserlassenden Organs als Bundesregierung"
    | .disputed => fact src "Identität des verordnungserlassenden Organs ist streitig" .disputed
  let matter := match subject with
    | .listOfOperatingCosts => Guard.top
    | .other => Guard.bottom
    | .unknown => gap src "Sachlicher Gegenstand der Verordnung über Aufstellung der Betriebskosten"
    | .disputed => fact src "Gegenstand der Verordnung ist streitig" .disputed
  emit "delegation-to-federal-government-without-bundesrat-consent" [src] "Aufstellung der Betriebskosten"
    "§ 556 Abs. 1 Satz 4 ermächtigt die Bundesregierung zu Vorschriften über die Aufstellung der Betriebskosten ohne Zustimmung des Bundesrates."
    (.all [body,matter])

inductive BillingMode where
  | flatRate | advance | other | unknown | disputed
  deriving Repr

structure BillingAgreement where
  lease : LeaseRef
  id : String
  agreedAt : Tick
  mode : BillingMode
  legallyAgreed : Evidence := .unknown
  permittedUnderOtherProvisions : Evidence := .unknown
  advanceCents : Datum Nat := .unknown
  advanceLegallyReasonable : Evidence := .unknown
  deriving Repr

def BillingAgreement.context (a : BillingAgreement) (l : LeaseContext) (atTime : Tick) (src : String) : Guard :=
  if a.lease != l.key || a.id.isEmpty then gap src "Abrechnungsvereinbarung für dieses Mietverhältnis"
  else .all [residentialContract l atTime src,
    .check "Bezeichnete Abrechnungsvereinbarung ist bis zur Prüfung getroffen" (a.agreedAt ≤ atTime),
    fact src "Die Parteien trafen die bezeichnete Vereinbarung über die Betriebskosten" a.legallyAgreed]

def BillingAgreement.advances (a : BillingAgreement) (src : String) : Guard :=
  match a.mode with
  | .advance => .top
  | .flatRate | .other => .bottom
  | .unknown => gap src "Die vertragliche Ausgestaltung als Betriebskostenvorauszahlung"
  | .disputed => fact src "Ausgestaltung als Vorauszahlung ist streitig" .disputed

def BillingAgreement.findings (a : BillingAgreement) (l : LeaseContext) (atTime : Tick) : List (Branch String) :=
  let both := match a.mode with
    | .flatRate | .advance => Guard.top
    | .other => Guard.bottom
    | .unknown => gap billingModeSource "Vereinbarte Pauschale oder Vorauszahlung für Betriebskosten"
    | .disputed => fact billingModeSource "Gewählter Abrechnungsmodus ist streitig" .disputed
  let basis := .all [a.context l atTime adequateAdvanceSource, a.advances adequateAdvanceSource,
    a.advanceCents.checked "Höhe der vereinbarten Betriebskostenvorauszahlung in Cent" [adequateAdvanceSource] fun _ => .top]
  let reasonableness := fact adequateAdvanceSource "Die vereinbarte Höhe dieser Vorauszahlung ist rechtlich angemessen" a.advanceLegallyReasonable
  let subject := l.key.subject ++ " · " ++ a.id
  [emit "flat-rate-or-advance-may-be-agreed" [billingModeSource] subject
      "Die Parteien können die bezeichnete Pauschale oder Vorauszahlung ausweisen. Die entgegenstehenden anderen Vorschriften sind hier ausgeräumt."
      (.all [a.context l atTime billingModeSource,both,
        fact billingModeSource "Vorbehaltene anderweitige Vorschriften lassen den konkret vereinbarten Modus zu" a.permittedUnderOtherProvisions])
      (some a.agreedAt),
   emit "agreed-advance-meets-reasonableness-requirement" [adequateAdvanceSource] subject
      "Die vereinbarte Vorauszahlung erfüllt das Erfordernis einer angemessenen Höhe." (.all [basis,reasonableness]) (some a.agreedAt),
   emit "agreed-advance-is-not-permitted-in-this-amount" [adequateAdvanceSource] subject
      "Die Vorauszahlung darf in der nachgewiesenen unangemessenen Höhe nicht vereinbart werden." (.all [basis,.deny reasonableness])
      (some a.agreedAt)]

structure FiberRef where
  cost : CostRef
  project : String
  dwelling : String
  deriving Repr, BEq

structure FiberReview where
  ref : FiberRef
  reviewedAt : Tick
  projectAgreement : Occurrence
  perDwellingTotalCents : Datum Nat := .unknown
  feeQualifiesUnderSection72TKG : Evidence := .unknown
  totalMatchesSection72CostBasis : Evidence := .unknown
  economicallyImplemented : Evidence := .unknown
  deriving Repr

def FiberReview.expensive (p : FiberReview) : Guard := .all [
  fact comparedOffersSource "Betrag beruht auf den gesetzlichen Gesamtkosten der Glasfasermaßnahme je Wohneinheit"
    p.totalMatchesSection72CostBasis,
  p.perDwellingTotalCents.checked "Nach § 72 Abs. 2 Satz 4 TKG bezifferte Gesamtkosten je Wohneinheit" [comparedOffersSource] fun cents =>
    .check "Maßnahme ist aufwändig, weil die Gesamtkosten 300 EUR je Wohneinheit überschreiten" (cents > 30000)]

structure FiberOffer where
  project : FiberRef
  id : String
  provider : String
  obtained : Occurrence
  agreement : String
  orderBeforeAgreementAtCommonTick : Evidence := .unknown
  legallyQualifyingComparableOffer : Evidence := .unknown
  deriving Repr

def FiberOffer.applies (o : FiberOffer) (p : FiberReview) : Guard :=
  let src := comparedOffersSource
  if o.project != p.ref || o.agreement != p.projectAgreement.name || o.id.isEmpty || o.provider.isEmpty then
    gap src "Geprüftes Angebot für diese Glasfaservereinbarung und Wohneinheit"
  else .all [observed o.obtained p.reviewedAt src "Das bezeichnete Vergleichsangebot wurde tatsächlich eingeholt",
    observed p.projectAgreement p.reviewedAt src "Die Glasfaserbereitstellung wurde tatsächlich vereinbart",
    (if o.obtained.established == .yes && p.projectAgreement.established == .yes then
      AssignmentDebtorProtection.precedes o.obtained.atTime p.projectAgreement.atTime o.orderBeforeAgreementAtCommonTick
        "Das Angebot ist vor Vereinbarung der Glasfaserbereitstellung eingeholt" src else .top),
    fact src "Es handelt sich für dieses Projekt um ein rechtlich einschlägiges Vergleichsangebot" o.legallyQualifyingComparableOffer]

def FiberOffer.conflictsWith (first second : FiberOffer) (agreementAt : Tick) : Bool :=
  !first.id.isEmpty && first.id == second.id && first.project == second.project && first.agreement == second.agreement &&
  ((!first.provider.isEmpty && !second.provider.isEmpty && first.provider != second.provider) ||
    incompatibleEvidence first.obtained.established second.obtained.established ||
    incompatibleEvidence first.legallyQualifyingComparableOffer second.legallyQualifyingComparableOffer ||
    (first.obtained.established == .yes && second.obtained.established == .yes &&
      (first.obtained.atTime != second.obtained.atTime ||
        (first.obtained.atTime == agreementAt &&
          incompatibleEvidence first.orderBeforeAgreementAtCommonTick second.orderBeforeAgreementAtCommonTick))))

structure FiberOfferReview where
  project : FiberRef
  agreement : String
  reviewedAt : Tick
  offers : List FiberOffer := []
  legallyPossibleOffers : Datum Nat := .unknown
  selected : Option String := none
  offeredAndSelectedSearchComplete : Evidence := .unknown
  selectedMostEconomical : Evidence := .unknown
  deriving Repr

def FiberOfferReview.comparison (r : FiberOfferReview) (p : FiberReview) : Guard :=
  let src := comparedOffersSource
  if r.project != p.ref || r.agreement != p.projectAgreement.name || r.reviewedAt != p.reviewedAt then
    gap src "Angebotsakte und Auswahl zur konkret bezeichneten Glasfaservereinbarung"
  else
    let relevant := r.offers.filter fun o => o.project == p.ref && o.agreement == p.projectAgreement.name
    let conflicting := relevant.any fun a => relevant.any fun b => a.conflictsWith b p.projectAgreement.atTime
    let accepted := relevant.filter fun o => (o.applies p).established
    let uncertain := relevant.filter fun o => !(o.applies p).established false && !(o.applies p).established
    let names := accepted.map (·.id)
    let distinct := names.eraseDups.length
    let enough := fun possible =>
      let required := min 3 possible
      if distinct ≥ required then .top
      else if r.offeredAndSelectedSearchComplete == .yes && uncertain.isEmpty then
        .check "Es wurden ausreichend viele rechtlich mögliche Angebote vor Vereinbarung eingeholt" false
      else gap src "Weitere rechtlich einschlägige Vergleichsangebote können vorliegen"
    let minimum := match r.legallyPossibleOffers with
      | .found possible =>
        if possible < distinct then fact src "Mehr rechtlich einschlägige Angebote sind nachgewiesen als nach der Akte möglich waren" .disputed
        else enough possible
      | .disputed => fact src "Anzahl rechtlich möglicher Vergleichsangebote ist widersprüchlich belegt" .disputed
      | .unknown => if distinct ≥ 3 then .top else
        gap src "Rechtlich ermittelte Zahl verfügbarer Vergleichsangebote"
    let selection := match r.selected with
      | none => gap src "Auswahl des wirtschaftlichsten eingeholten Angebots"
      | some id => .any [
          .any ((relevant.filter (·.id == id)).map (·.applies p)),
          fact src "Ein weiterer geeigneter Beleg für das gewählte Angebot ist möglich" (absentEvidence r.offeredAndSelectedSearchComplete)]
    if conflicting then
      fact src "Zeitpunkt, Anbieter oder Eignung desselben konkret bezeichneten Vergleichsangebots sind widersprüchlich belegt" .disputed
    else .all [minimum,selection,
      fact src "Das ausgewählte Angebot ist wirtschaftlich das beste der rechtlich einschlägigen eingeholten Angebote"
        r.selectedMostEconomical]

def FiberReview.findings (p : FiberReview) (l : LeaseContext) (offers : Option FiberOfferReview) : List (Branch String) :=
  let scope := .all [p.ref.cost.context l p.reviewedAt economicalFiberSource,
    .check "Glasfaserprojekt und betroffene Wohneinheit sind zugeordnet" (!p.ref.project.isEmpty && !p.ref.dwelling.isEmpty),
    fact economicalFiberSource "Das konkret verlangte Entgelt fällt unter § 72 Abs. 1 TKG" p.feeQualifiesUnderSection72TKG]
  let economy := fact economicalFiberSource "Die konkrete Glasfasermaßnahme wurde wirtschaftlich umgesetzt" p.economicallyImplemented
  let proof := match offers with
    | some quotes => quotes.comparison p
    | none => gap comparedOffersSource "Nachweis zu Zahl, Rechtszeitpunkt und Wirtschaftlichkeit der eingeholten Angebote"
  let expensive := p.expensive
  let subject := l.key.subject ++ " · " ++ p.ref.project ++ " · " ++ p.ref.dwelling
  [emit "fibre-tenant-may-not-be-charged-for-uneconomical-implementation" [economicalFiberSource] subject
      "Der Mieter muss das Glasfaserbereitstellungsentgelt bei unwirtschaftlicher Umsetzung nach § 556 Abs. 3a Satz 1 nicht tragen."
      (.all [scope,.deny economy]) (some p.reviewedAt),
   emit "fibre-project-is-expensive-and-offer-rules-apply" [comparedOffersSource] subject
      "Die aufwändige Maßnahme erfordert vor Vereinbarung die rechtlich möglichen Vergleichsangebote bis zu drei und die Auswahl des wirtschaftlichsten Angebots."
      (.all [scope,expensive]) (some p.reviewedAt),
   emit "fibre-expensive-project-fails-offer-requirements" [comparedOffersSource,economicalFiberSource] subject
      "Der Mieter muss das Entgelt für diese aufwändige Maßnahme mangels hinreichender Angebotsprüfung nach Satz 2 nicht tragen."
      (.all [scope,expensive,.deny proof]) (some p.reviewedAt),
   emit "fibre-additional-conditions-for-charging-are-met" [economicalFiberSource,comparedOffersSource] subject
      "Die Voraussetzungen des § 556 Abs. 3a für die wirtschaftliche Glasfaserbereitstellung sind im bezeichneten Umfang erfüllt."
      (.all [scope,economy,.any [.deny expensive,.all [expensive,proof]]]) (some p.reviewedAt)]

inductive AdverseDepartureScope where
  | allocationAndCatalogue | advanceAmount | accountingAndExclusions | fiberCharge
  | other | unknown | disputed
  deriving Repr

structure TenantDeparture where
  lease : LeaseRef
  term : String
  assessedAt : Tick
  scope : AdverseDepartureScope
  termLegallyAgreed : Evidence := .unknown
  disadvantageousToTheTenant : Evidence := .unknown
  deriving Repr

def TenantDeparture.ineffectiveness (e : TenantDeparture) (l : LeaseContext) (t : Tick) : Branch String :=
  let src := tenantProtectionSource
  let affected := match e.scope with
    | .allocationAndCatalogue | .advanceAmount | .accountingAndExclusions | .fiberCharge => Guard.top
    | .other => Guard.bottom
    | .unknown => gap src "Normaussage des § 556, von der die konkrete Klausel abweicht"
    | .disputed => fact src "Regelungsgegenstand der abweichenden Vereinbarung ist streitig" .disputed
  let bound := if e.lease != l.key || e.assessedAt != t || e.term.isEmpty then
    gap src "Die belegte Abrede betrifft den geprüften Mietvertrag und Bewertungszeitpunkt"
  else .all [residentialContract l t src,affected,
    fact src "Die konkret bezeichnete Klausel ist zwischen den Vertragsparteien vereinbart" e.termLegallyAgreed,
    fact src "Die Klausel weicht von der bezeichneten Regel zum Nachteil des Mieters ab" e.disadvantageousToTheTenant]
  emit "listed-tenant-adverse-agreement-is-ineffective" [src] (l.key.subject ++ " · " ++ e.term)
    "Die zum Nachteil des Mieters von einer im Gesetz bezeichneten Vorschrift abweichende Vereinbarung ist nach § 556 Abs. 5 unwirksam."
    bound (some t)

end GermanLegalLean.BGB.LeaseOperatingCosts
