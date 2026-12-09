import GermanLegalLean.Statutes.BGB.ConsumerGoodsDelivery
import GermanLegalLean.Statutes.BGB.DigitalProductConformity

namespace GermanLegalLean.BGB.ConsumerGoodsDigitalElements

open PurchaseDefectRemediesAndLimitation (DatedOccurrence StatutoryScope sameSale)
open PurchaseProductConformity (Examination)
open DigitalProductScope (UnitRef ProductKind)
open DigitalProductConformity (Interval UpdateRef Release UpdateNotice)
open PerformanceBreach (Occurrence Record LastAllowed)

abbrev DigitalContext := DigitalProductScope.Context
abbrev Sale := PurchaseObligationsAndLegalDefects.Sale
abbrev carrierExclusionId := "bgb.475a.1.1.carrier-displaces-defect-remedies"
abbrev carrierSubstitutionId := "bgb.475a.1.2.carrier-substitutes-digital-subtitle"
abbrev separableScopeId := "bgb.475a.2.1.separable-digital-part"
abbrev separableTimingId := "bgb.475a.2.1.1.digital-part-delivery-and-time"
abbrev separableDefectsId := "bgb.475a.2.1.2.digital-part-defect-rights"
abbrev separableSubstitutionId := "bgb.475a.2.2.separable-part-substitutes-digital-subtitle"
abbrev essentialGoodsId := "bgb.475b.1.1.essential-digital-elements-sold-with-provision"
abbrev doubtId := "bgb.475b.1.2.sellers-undertaking-in-case-of-doubt"
abbrev cumulativeId := "bgb.475b.2.1.cumulative-quality-groups-at-risk-and-update-periods"
abbrev subjectiveGoodsId := "bgb.475b.3.1.1.subjective-requirements-under-434"
abbrev contractualUpdatesId := "bgb.475b.3.1.2.contracted-update-duty-and-period"
abbrev objectiveGoodsId := "bgb.475b.4.1.1.objective-requirements-under-434"
abbrev expectedPeriodId := "bgb.475b.4.1.2.consumer-expected-duration"
abbrev objectiveUpdatesId := "bgb.475b.4.1.2.necessary-update-delivery"
abbrev updateInformationId := "bgb.475b.4.1.2.information-about-necessary-update"
abbrev noInstallationId := "bgb.475b.5.1.liability-exception-for-omitted-update"
abbrev warningId := "bgb.475b.5.1.1.information-on-availability-and-consequences"
abbrev faultlessInstructionsId := "bgb.475b.5.1.2.omission-unrelated-to-bad-instructions"
abbrev mountingId := "bgb.475b.6.1.1.mounting-under-434"
abbrev properInstallationId := "bgb.475b.6.1.2.a.proper-digital-installation"
abbrev wrongInstallationId := "bgb.475b.6.1.2.b.improper-without-disqualifying-cause"
abbrev continuousId := "bgb.475c.1.1.contractually-continuing-digital-provision"
abbrev indefiniteId := "bgb.475c.1.2.expected-duration-if-not-agreed"
abbrev continuousLiabilityId := "bgb.475c.2.1.elements-conform-throughout-provision"
abbrev twoYearFloorId := "bgb.475c.2.1.two-year-floor-from-delivery-of-goods"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def unresolved (source label : String) : Guard := premise source label .unknown
private def finding (id subject outcome : String) (sources : List String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then t else none⟩

private def toEvidence (condition : Guard) : Evidence :=
  if condition.established then .yes else if condition.established false then .no else
  if condition.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

inductive AffectedPart where
  | thing | digital (id : String) | physicalCarrier (id : String) | uncertain | disputed
  deriving Repr

structure GoodsContext where
  purchase : ConsumerGoodsDelivery.Facts
  conclusion : Option DatedOccurrence
  digital : DigitalContext
  physicalCarrier : Option String := none
  deriving Repr

def GoodsContext.sale (f : GoodsContext) : Sale := f.purchase.sale

def GoodsContext.now (f : GoodsContext) : Tick := f.sale.asOf

def GoodsContext.unit (f : GoodsContext) : UnitRef := ⟨f.sale.id, f.digital.product.id, f.sale.thing, none⟩

def GoodsContext.relation (f : GoodsContext) : Guard :=
  .all [f.unit.identified,
    .check "Kaufrechtsakte und Digitalakte bezeichnen denselben Kauf, die Parteien und den Bewertungszeitpunkt"
      (f.digital.contract.id == f.sale.id && f.digital.contract.customer == f.sale.buyer && f.digital.contract.business == f.sale.seller &&
        f.digital.contract.atTime == f.sale.conclusion.atTime && f.digital.asOf == f.now)]

def GoodsContext.pinnedEdition (f : GoodsContext) : Guard :=
  let statutory : StatutoryScope := ⟨f.sale, f.conclusion, .unknown, .unknown⟩
  match statutory.edition with
  | .current => premise essentialGoodsId "Art. 229 §§ 58 und 72 EGBGB ordnen den bezeichneten Kauf dem geprüften aktuellen Normenstand zu" .yes
  | .before2022 => premise essentialGoodsId "Kaufdatum liegt gemäß Art. 229 § 58 EGBGB außerhalb des geprüften aktuellen Normenstands" .no
  | .from2022BeforeRepairAct => premise essentialGoodsId "Art. 229 § 72 EGBGB verweist für diesen Kauf auf die eigenständig zu prüfende frühere Fassung der §§ 434 bis 479" .no
  | .unknown => unresolved essentialGoodsId "Kalendertag dieses Kaufs und normativer Übergang zum geprüften aktuellen Stand"
  | .disputed => premise essentialGoodsId "Rechtlich erheblicher Vertragstag ist streitig" .disputed

def GoodsContext.scope (f : GoodsContext) : Guard :=
  .all [f.purchase.supplementary, f.pinnedEdition, f.relation]

def GoodsContext.linkedToThisThing (f : GoodsContext) (source : String) : Guard :=
  match f.digital.linked with
  | .linked link => .all [.check "Verbundene oder enthaltende Sache ist gerade die Ware des bezeichneten Kaufs" (link.id == f.sale.thing),
      f.digital.linked.underThisContract f.digital.product.id]
  | .independent => .bottom
  | .unknown => unresolved source "Verbindung oder Enthaltensein in genau der bezeichneten Ware desselben Kaufs"
  | .disputed => premise source "Zuordnung des Nutzungsverbunds zur Kaufsache ist streitig" .disputed

def GoodsContext.carrierScope (f : GoodsContext) : Guard :=
  .all [f.scope, f.digital.carrier, match f.physicalCarrier with
    | some carrier => .check "Der ausschließlich als Träger dienende körperliche Gegenstand ist gerade die verkaufte Sache"
        (!carrier.isEmpty && carrier == f.sale.thing)
    | none => unresolved carrierExclusionId "Rechtlich zugeordneter ausschließlicher physischer Inhaltsträger derselben Kaufsache"]

def GoodsContext.separable (f : GoodsContext) (part : AffectedPart) : Guard :=
  .all [f.scope, f.digital.product.kind.digital, .deny f.digital.carrier, f.linkedToThisThing separableScopeId,
    match part with
    | .digital id => .check "Ausschluss bezieht sich auf genau den bezeichneten digitalen Bestandteil des Kaufs" (id == f.digital.product.id)
    | .thing | .physicalCarrier _ => .bottom
    | .uncertain => unresolved separableScopeId "Betroffener Vertragsbestandteil ist gerade das digitale Produkt"
    | .disputed => premise separableScopeId "Betroffener Vertragsbestandteil ist streitig" .disputed,
    match f.digital.linked with
    | .linked link => premise separableScopeId "Ware kann ihre Funktionen auch ohne dieses digitale Produkt erfüllen" link.thingCanFunctionWithoutProduct
    | _ => unresolved separableScopeId "Funktionsfähigkeit der Kaufsache ohne das verbundene digitale Produkt"]

inductive PurchaseRule where
  | handover433OneFirstSentence | dueTime475One | defectDuty433OneSecondSentence | defects434To442
  | useRestitution475ThreeFirstSentence | consumerRemedies475FourToSeven | digitalDefects475bTo475e
  | derogation476 | presumption477
  deriving Repr

def GoodsContext.digitalDefectRoute (f : GoodsContext) (part : AffectedPart) : Guard :=
  .any [f.carrierScope, f.separable part]

def GoodsContext.digitalTimingRoute (f : GoodsContext) (part : AffectedPart) : Guard := f.separable part

def GoodsContext.displaces (f : GoodsContext) (part : AffectedPart) : PurchaseRule → Guard
  | .handover433OneFirstSentence | .dueTime475One => f.digitalTimingRoute part
  | .defectDuty433OneSecondSentence | .defects434To442 | .useRestitution475ThreeFirstSentence |
    .consumerRemedies475FourToSeven | .digitalDefects475bTo475e | .derogation476 | .presumption477 => f.digitalDefectRoute part

def GoodsContext.essential (f : GoodsContext) : Guard :=
  .all [f.scope, f.digital.product.kind.digital, .deny f.digital.carrier,
    f.linkedToThisThing essentialGoodsId, f.digital.linked.essentialGoods f.digital.product.id]

def GoodsContext.routingRules (f : GoodsContext) (part : AffectedPart) : List (Branch String) :=
  let subject := f.sale.subject
  let piece := s!"{f.sale.id}, Digitalprodukt {f.digital.product.id} zu {f.sale.thing}"
  [finding "carrier-defect-purchase-rules-displaced" subject
      "Für den ausschließlichen körperlichen Inhaltsträger verdrängt § 475a Absatz 1 die ausdrücklich genannten kaufrechtlichen Mängelregeln einschließlich § 475 Absatz 4 bis 7"
      [carrierExclusionId] f.carrierScope,
   finding "digital-subtitle-applies-to-carrier-defect-route" subject
      "Für die Mängelprüfung des ausschließlichen Inhaltsträgers tritt der Digitaluntertitel an die Stelle der verdrängten Bestimmungen"
      [carrierSubstitutionId] f.carrierScope,
   finding "carrier-digital-delivery-provisions-excluded" subject
      "Für den ausschließlichen körperlichen Inhaltsträger sind §§ 327b und 327c aus dem Digitaluntertitel ausgeschieden"
      [carrierSubstitutionId, DigitalProductScope.carrierDeliveryId] (.all [f.carrierScope, .deny f.digital.deliveryScope]),
   finding "nonessential-digital-part-in-same-sale" piece
      "Digitale Leistung gehört zwar zum selben Verbrauchsgüterkauf, ist aber für die Funktionen der Ware entbehrlich"
      [separableScopeId] (f.separable part),
   finding "buying-delivery-and-time-rules-excluded-for-digital-part" piece
      "§ 433 Absatz 1 Satz 1 und § 475 Absatz 1 werden für den digitalen Vertragsbestandteil verdrängt"
      [separableTimingId] (f.digitalTimingRoute part),
   finding "buying-defect-rules-excluded-for-digital-part" piece
      "Die in § 475a Absatz 2 Satz 1 Nummer 2 genannten Mängelvorschriften werden für den digitalen Vertragsbestandteil verdrängt"
      [separableDefectsId] (f.separable part),
   finding "digital-subtitle-substituted-for-nonessential-part" piece
      "Der Digitaluntertitel tritt insoweit an die Stelle der verdrängten Kaufvorschriften"
      [separableSubstitutionId] (f.separable part)]

inductive Undertaking where
  | bySeller (partOfThisSale : Evidence)
  | byThirdParty (party : String) (partOfThisSale : Evidence)
  | expresslyExcluded | legallyDoubtful | unknown | disputed
  deriving Repr

def Undertaking.doubtRule (d : Undertaking) (f : GoodsContext) : Guard :=
  match d with
  | .legallyDoubtful => .all [f.essential, f.digital.sellerDutyInDoubt]
  | .unknown => unresolved doubtId "Rechtlicher Zweifel über die Zuordnung des digitalen Elements zum Verkäufervertrag"
  | .disputed => premise doubtId "Umfang der Verkäuferverpflichtung ist streitig" .disputed
  | _ => .bottom

def Undertaking.binds (d : Undertaking) (f : GoodsContext) : Guard :=
  match d with
  | .bySeller supplied => premise essentialGoodsId "Der Verkäufer schuldet die Bereitstellung des funktional notwendigen Elements selbst" supplied
  | .byThirdParty actual supplied => .all [.check "Der in die Verkäuferverpflichtung einbezogene Dritte ist bezeichnet" (!actual.isEmpty && actual != f.sale.seller),
      premise essentialGoodsId "Der Verkäufer schuldet die Bereitstellung durch diesen Dritten" supplied]
  | .legallyDoubtful | .unknown | .disputed => d.doubtRule f
  | .expresslyExcluded => .bottom

inductive RequirementBasis where
  | contractual | objective
  deriving BEq, Repr

def RequirementBasis.source : RequirementBasis → String
  | .contractual => contractualUpdatesId
  | .objective => objectiveUpdatesId

structure ContractPeriod where
  ref : UnitRef
  span : Interval
  legallyBoundAgreedDuration : Evidence := .unknown
  deriving Repr

def ContractPeriod.valid (p : ContractPeriod) (f : GoodsContext) (source : String) : Guard :=
  .all [.check "Bestimmter Zeitraum wurde für den konkreten Kauf und dieses digitale Element ermittelt"
      (p.ref == f.unit && p.span.wellFormed && f.sale.conclusion.atTime ≤ p.span.starts),
    premise source "Dieser Zeitraum folgt rechtlich aus der konkreten vertraglichen Verpflichtung" p.legallyBoundAgreedDuration]

structure ExpectedPeriod where
  ref : UnitRef
  span : Interval
  considersNatureAndPurposeOfGoodsAndElements : Evidence := .unknown
  considersCircumstancesAndKindOfContract : Evidence := .unknown
  legallyExpected : Evidence := .unknown
  deriving Repr

def ExpectedPeriod.valid (p : ExpectedPeriod) (f : GoodsContext) (source : String) : Guard :=
  .all [.check "Objektiv erwartbarer Zeitraum wurde für den konkreten Kauf und dieses digitale Element bestimmt"
      (p.ref == f.unit && p.span.wellFormed && f.sale.conclusion.atTime ≤ p.span.starts),
    premise source "Art und Zwecke der Ware sowie der digitalen Elemente wurden berücksichtigt" p.considersNatureAndPurposeOfGoodsAndElements,
    premise source "Umstände des Einzelfalls und Art des konkreten Vertrags wurden berücksichtigt" p.considersCircumstancesAndKindOfContract,
    premise source "Dieser Zeitraum ist rechtlich aus Sicht des Verbrauchers zu erwarten" p.legallyExpected]

inductive OngoingSupply where
  | singleOrSeries | ongoingWithAgreedPeriod (p : ContractPeriod) | ongoingWithNoAgreedDuration (begins : Tick)
  | ongoingWithUnclearDuration | unknown | disputed
  deriving Repr

def OngoingSupply.isOngoing : OngoingSupply → Guard
  | .singleOrSeries => .bottom
  | .ongoingWithAgreedPeriod _ | .ongoingWithNoAgreedDuration _ | .ongoingWithUnclearDuration => .top
  | .unknown => unresolved continuousId "Vertrag verpflichtet den Verkäufer zur dauerhaften Bereitstellung des konkreten digitalen Elements"
  | .disputed => premise continuousId "Vertragliche Pflicht zur dauerhaften digitalen Bereitstellung ist streitig" .disputed

structure TwoYearFloor where
  ref : UnitRef
  deliveryEvent : String
  deliveredAt : Tick
  endsBefore : Tick
  legalCalculation : Evidence := .unknown
  deriving Repr

def TwoYearFloor.covers (floor : TwoYearFloor) (f : GoodsContext) (handover : DatedOccurrence) (time : Tick) : Guard :=
  if floor.ref == f.unit && floor.deliveryEvent == handover.occurrence.name && floor.deliveredAt == handover.occurrence.atTime then
    .all [.check "Das rechtlich ermittelte Mindestende liegt nach Ablieferung der Ware" (floor.deliveredAt < floor.endsBefore),
      premise twoYearFloorId "Erstes Fristende nach der zweijährigen gesetzlichen Mindestdauer ist kalendarisch bestimmt" floor.legalCalculation,
      match floor.legalCalculation with
      | .yes => .check "Geprüfter Zeitpunkt liegt in der Mindestdauer ab der Ablieferung dieser Ware" (floor.deliveredAt ≤ time && time < floor.endsBefore)
      | _ => unresolved twoYearFloorId "Rechtlich ermittelte Mindestdauer ab Ablieferung dieser Ware"]
  else unresolved twoYearFloorId "Mindestdauerbeleg betrifft eine andere Ablieferung oder einen anderen Kaufgegenstand"

structure UpdateDeviation where
  ref : UpdateRef
  feature : String
  seller : String
  consumer : String
  disclosure : Occurrence
  consumerDeclaration : Occurrence
  agreement : Occurrence
  informedSpecifically : Evidence := .unknown
  expresslyAgreed : Evidence := .unknown
  separatelyAgreed : Evidence := .unknown
  noOtherLegalObstacle : Evidence := .unknown
  deriving Repr

def UpdateDeviation.valid (d : UpdateDeviation) (f : GoodsContext) (update : UpdateRef) (feature : String) : Guard :=
  let first := "bgb.476.1.2.1.prior-consumer-notice-of-named-deviation"
  let second := "bgb.476.1.2.2.express-and-separate-consumer-agreement"
  .all [.check "Objektive Aktualisierungsabweichung betrifft genau dieses Update, Merkmal und beide Kaufparteien"
      (d.ref == update && d.feature == feature && !feature.isEmpty && d.consumer == f.sale.buyer && d.seller == f.sale.seller),
    d.disclosure.observed f.now "Gesonderter Vorabhinweis auf das bezeichnete abweichende Merkmal" [first],
    d.consumerDeclaration.observed f.now "Abgabe der Vertragserklärung durch den Verbraucher" [first],
    d.agreement.observed f.now "Konkrete abweichende Vereinbarung im Kaufvertrag" [second],
    .check "Besondere Information erfolgte vor der Verbrauchererklärung. Vereinbarung gehört zum konkreten Vertragsschluss"
      (d.disclosure.atTime < d.consumerDeclaration.atTime && d.consumerDeclaration.atTime ≤ f.sale.conclusion.atTime &&
        d.disclosure.atTime < d.agreement.atTime && d.agreement.atTime ≤ f.sale.conclusion.atTime),
    premise first "Der Verbraucher wurde gerade auf dieses abweichende objektive Merkmal eigens hingewiesen" d.informedSpecifically,
    premise second "Gerade diese Abweichung wurde ausdrücklich vereinbart" d.expresslyAgreed,
    premise second "Gerade diese Abweichung wurde gesondert vereinbart" d.separatelyAgreed,
    premise second "Sonstige Voraussetzungen der Wirksamkeit dieser konkreten Abweichung sind erfüllt" d.noOtherLegalObstacle]

structure GoodsUpdateRelease where
  transmission : Release
  sufficientUpdateForThisDuty : Evidence := .unknown
  deriving Repr

def GoodsUpdateRelease.by (record : GoodsUpdateRelease) (ref : UpdateRef) (earliest t : Tick) (source : String) : Guard :=
  .all [record.transmission.by ref earliest t source,
    premise source "Bereitgestellte Aktualisierung erfüllt inhaltlich die konkret geschuldete Aktualisierungspflicht"
      record.sufficientUpdateForThisDuty]

structure UpdateRecord where
  ref : UpdateRef
  feature : String
  basis : RequirementBasis
  becameRelevant : Occurrence
  requiredOrAgreed : Evidence := .unknown
  agreedPeriod : Option ContractPeriod := none
  lastProvision : LastAllowed := {}
  lastInformation : LastAllowed := {}
  releases : Record GoodsUpdateRelease := {}
  notices : Record UpdateNotice := {}
  deviation : Record UpdateDeviation := {}
  deriving Repr

def UpdateRecord.period (u : UpdateRecord) (expected : Option ExpectedPeriod) : Option Interval :=
  match u.basis with
  | .contractual => u.agreedPeriod.map (·.span)
  | .objective => expected.map (·.span)

def UpdateRecord.belongs (u : UpdateRecord) (f : GoodsContext) : Guard :=
  .check "Update und Merkmal sind dem konkreten Kauf, der Ware und diesem digitalen Element zugeordnet"
    (u.ref.unit == f.unit && !u.ref.id.isEmpty && !u.feature.isEmpty && !u.becameRelevant.name.isEmpty)

def UpdateRecord.required (u : UpdateRecord) (f : GoodsContext) (expected : Option ExpectedPeriod) (t : Tick) : Guard :=
  let source := u.basis.source
  .all [u.belongs f, u.becameRelevant.observed t "Rechtlich einschlägiges Aktualisierungsereignis" [source],
    match u.basis with
    | .contractual => .all [premise source "Diese konkrete Aktualisierung ist im Kaufvertrag vereinbart" u.requiredOrAgreed,
        match u.agreedPeriod with
        | some period => .all [period.valid f source, .check "Aktualisierung wird im vereinbarten Zeitraum geschuldet"
            (period.span.contains u.becameRelevant.atTime)]
        | none => unresolved source "Vertraglich vereinbarter Aktualisierungszeitraum"]
    | .objective => .all [premise source "Diese konkrete Aktualisierung ist zur Erhaltung der Vertragsmäßigkeit erforderlich" u.requiredOrAgreed,
        match expected with
        | some period => .all [period.valid f expectedPeriodId, .check "Aktualisierungsbedarf liegt im rechtlich erwartbaren Zeitraum"
            (period.span.contains u.becameRelevant.atTime)]
        | none => unresolved expectedPeriodId "Objektiv zu erwartender Zeitraum der Aktualisierungspflicht",
        .deny (u.deviation.guard "Wirksame für dieses Update vereinbarte Abweichung nach § 476 Absatz 1" [source]
          (fun d => d.valid f u.ref u.feature))]]

private def meetsDeadline (deadline : LastAllowed) (begin t : Tick) (source role : String) (actual : Tick → Guard) : Guard :=
  match deadline.last with
  | some last => .all [.check "Rechtlich relevanter Fälligkeitszeitpunkt liegt am oder nach dem zugeordneten Beginn" (begin ≤ last),
      premise source (role ++ " ist für das konkret bezeichnete Update rechtlich bestimmt") deadline.legallyDetermined,
      match deadline.legallyDetermined with
      | .yes => .any [actual (min last t), .check "Bewertung erfolgt vor oder noch an der letzten zulässigen Zeitmarke" (t ≤ last)]
      | _ => unresolved source ("Maßgebliche Zeit für " ++ role)]
  | none => unresolved source ("Kalendarisch bestimmte letzte Zeitmarke für " ++ role)

def UpdateRecord.availableBy (u : UpdateRecord) (t : Tick) (source : String) : Guard :=
  u.releases.guard "Konkretes Update dem Verbraucher bereitgestellt" [source]
    (fun release => release.by u.ref u.becameRelevant.atTime t source)

def UpdateRecord.informedBy (u : UpdateRecord) (t : Tick) (warning : Bool) : Guard :=
  u.notices.guard "Konkrete Information über die Aktualisierung" [updateInformationId] (fun n =>
    .all [n.by u.ref u.becameRelevant.atTime t updateInformationId,
      if warning then premise warningId "Die konkrete Information erläutert die Folgen einer unterlassenen Installation"
        n.informedAboutConsequencesOfNotInstalling else .top])

def UpdateRecord.provisionCompliesThrough (u : UpdateRecord) (t : Tick) : Guard :=
  meetsDeadline u.lastProvision u.becameRelevant.atTime t u.basis.source "Bereitstellung"
    (fun cutoff => u.availableBy cutoff u.basis.source)

def UpdateRecord.informationCompliesThrough (u : UpdateRecord) (t : Tick) : Guard :=
  match u.basis with
  | .contractual => .top
  | .objective => meetsDeadline u.lastInformation u.becameRelevant.atTime t updateInformationId "Unterrichtung"
      (fun cutoff => u.informedBy cutoff false)

def UpdateRecord.observedCompliance (u : UpdateRecord) (f : GoodsContext) (p : Option ExpectedPeriod) (t : Tick) : Guard :=
  let duty := u.required f p t
  .any [.deny duty, .all [duty, u.provisionCompliesThrough t, u.informationCompliesThrough t]]

inductive InstallationMethod where
  | proper | improper | unknown | disputed
  deriving Repr

inductive InstructionOrigin where
  | seller | elementProvider (who : String) | other | unknown | disputed
  deriving Repr

structure InstructionCause where
  ref : UnitRef
  item : String
  origin : InstructionOrigin
  issued : Occurrence
  legallyProvidedByThisActor : Evidence := .unknown
  instructionsDefective : Evidence := .unknown
  causedFaultyInstallation : Evidence := .unknown
  deriving Repr

def InstructionCause.qualified (a : InstructionCause) (f : GoodsContext) (provider : Option String) (t : Tick) : Guard :=
  .all [.check "Anleitung bezieht sich auf dasselbe digitale Element und dieselbe Kaufsache" (a.ref == f.unit && a.item == f.sale.thing),
    a.issued.observed t "Tatsächlich übergebene oder zur Verfügung gestellte Installationsanleitung" [wrongInstallationId],
    premise wrongInstallationId "Die bezeichnete Anleitung ist dem Verbraucher durch den genannten Akteur tatsächlich übergeben worden"
      a.legallyProvidedByThisActor,
    (match a.origin with
    | .seller => .top
    | .elementProvider name => match provider with
      | some authorized => .check "Anleitung stammt vom festgestellten Bereitsteller gerade dieses digitalen Elements" (!name.isEmpty && name == authorized)
      | none => unresolved wrongInstallationId "Identität des Bereitstellers als Herausgeber der mangelhaften Anleitung"
    | .other => .bottom
    | .unknown => unresolved wrongInstallationId "Herkunft der Installationsanleitung von Verkäufer oder Digitalbereitsteller"
    | .disputed => premise wrongInstallationId "Herkunft der Installationsanleitung ist streitig" .disputed),
    premise wrongInstallationId "Konkrete Anleitung des Verkäufers oder Bereitstellers war mangelhaft" a.instructionsDefective,
    premise wrongInstallationId "Dieser Mangel der Anleitung hat die konkret unsachgemäße Installation verursacht" a.causedFaultyInstallation]

structure InstallationAssessment where
  ref : UnitRef
  observationTime : Tick
  installationRequired : Evidence := .unknown
  method : InstallationMethod := .unknown
  sellerInstallationCausedImpropriety : Evidence := .unknown
  instructionCause : Record InstructionCause := {}
  deriving Repr

def InstallationAssessment.known (i : InstallationAssessment) (f : GoodsContext) (atTime : Tick) : Guard :=
  if i.ref == f.unit && i.observationTime == atTime then
    .check "Installationsbeurteilung bezieht sich auf einen gegenwärtigen oder vergangenen Zustand" (atTime ≤ f.now)
  else unresolved wrongInstallationId "Installationsbefund für genau dieses Element und diesen rechtlich maßgeblichen Zeitpunkt"

def InstallationAssessment.proper (i : InstallationAssessment) : Guard :=
  match i.method with
  | .proper => .top
  | .improper => .bottom
  | .unknown => unresolved properInstallationId "Digitale Installation sachgemäß vorgenommen"
  | .disputed => premise properInstallationId "Ordnungsmäßigkeit der digitalen Installation ist streitig" .disputed

def InstallationAssessment.improperButConforming (i : InstallationAssessment) (f : GoodsContext) (provider : Option String) (t : Tick) : Guard :=
  .all [.deny i.proper,
    .deny (premise wrongInstallationId "Unsachgemäße Installation des Unternehmers hat den Fehler verursacht" i.sellerInstallationCausedImpropriety),
    .deny (i.instructionCause.guard "Kausale fehlerhafte Anleitung des Unternehmers oder des Bereitstellers" [wrongInstallationId]
      (fun a => a.qualified f provider t))]

def InstallationAssessment.complies (i : InstallationAssessment) (f : GoodsContext) (provider : Option String) (t : Tick) : Guard :=
  .all [i.known f t,
    let necessary := premise properInstallationId "Installation der digitalen Elemente ist im geprüften Umfang vorzunehmen" i.installationRequired
    .any [.deny necessary, .all [necessary, .any [i.proper, i.improperButConforming f provider t]]]]

structure InstallationException where
  ref : UpdateRef
  defect : String
  assessedAt : Tick
  exactDeficiencyObserved : Evidence := .unknown
  reasonableEnd : LastAllowed := {}
  installed : Record DigitalProductConformity.Installation := {}
  onlyDueToAbsence : Evidence := .unknown
  failureCausedByBadProvidedInstructions : Evidence := .unknown
  warningAttributableToSeller : Evidence := .unknown
  deriving Repr

def InstallationException.proven (i : InstallationException) (u : UpdateRecord) (g : GoodsContext) (period : Option ExpectedPeriod) : Guard :=
  .all [.check "Einwand betrifft eine gesetzliche Aktualisierung des konkret bezeichneten Elements und Mangel"
      (u.basis == .objective && i.ref == u.ref && i.ref.unit == g.unit && !i.defect.isEmpty && i.assessedAt ≤ g.now),
    premise noInstallationId "Der konkret beurteilte Sachmangel wurde festgestellt" i.exactDeficiencyObserved,
    u.required g period i.assessedAt,
    premise noInstallationId "Der Sachmangel beruht ausschließlich auf dem Fehlen genau dieses Updates" i.onlyDueToAbsence,
    .deny (premise faultlessInstructionsId "Nichtinstallation oder unsachgemäße Installation beruht auf einer dem Verbraucher bereitgestellten mangelhaften Installationsanleitung"
      i.failureCausedByBadProvidedInstructions),
    match i.reasonableEnd.last with
    | some last => .all [premise noInstallationId "Angemessene Installationsfrist für dieses Update und ihre letzte Marke sind gesetzt"
          i.reasonableEnd.legallyDetermined,
        if i.reasonableEnd.legallyDetermined == .yes then
          .all [.check "Installationsfrist liegt nach dem Anlass und ist im Bewertungszeitpunkt abgelaufen"
              (u.becameRelevant.atTime ≤ last && last < i.assessedAt),
            u.availableBy last noInstallationId,
            u.informedBy last true,
            premise warningId "Die konkrete Warnung ist dem Unternehmer als seine Unterrichtung zuzurechnen" i.warningAttributableToSeller,
            .deny (i.installed.guard "Sachgemäße Installation durch den Verbraucher innerhalb der angemessenen Frist" [noInstallationId]
              (fun actual => actual.inTime u.ref u.becameRelevant.atTime last))]
        else unresolved noInstallationId "Rechtlich bestimmte Dauer und Ende der angemessenen Installationsfrist"]
    | none => unresolved noInstallationId "Ende der angemessenen Frist zur Installation dieses Updates"]

structure GoodsDelivery where
  sale : String
  thing : String
  recipient : String
  actual : DatedOccurrence
  isLegallyThisDelivery : Evidence := .unknown
  deriving Repr

def GoodsDelivery.qualifies (d : GoodsDelivery) (f : GoodsContext) : Guard := .all [
  .check "Ablieferung betrifft genau die Kaufsache, den Kauf und den Verbraucher"
    (d.sale == f.sale.id && d.thing == f.sale.thing && d.recipient == f.sale.buyer && f.sale.conclusion.atTime ≤ d.actual.occurrence.atTime),
  d.actual.scope f.now "Tatsächliche Ablieferung der bezeichneten Ware" twoYearFloorId,
  premise twoYearFloorId "Das Ereignis ist die rechtlich erhebliche Ablieferung gerade dieser Ware" d.isLegallyThisDelivery]

structure DigitalSnapshot where
  ref : UnitRef
  span : Interval
  representativeForExtent : Evidence := .unknown
  subjective : Evidence := .unknown
  objective : Evidence := .unknown
  mounting : Evidence := .unknown
  installation : Evidence := .unknown
  deriving Repr

def DigitalSnapshot.conformity (b : DigitalSnapshot) : Guard := .all [
  premise cumulativeId "Subjektive Anforderungen an das digitale Element in diesem Zeitraum erfüllt" b.subjective,
  premise cumulativeId "Objektive Anforderungen an das digitale Element in diesem Zeitraum erfüllt" b.objective,
  premise mountingId "Einschlägige Montageanforderungen im Umfang des digitalen Elements erfüllt" b.mounting,
  premise properInstallationId "Installationsanforderungen für das digitale Element in diesem Zeitraum erfüllt" b.installation]

structure Facts where
  context : GoodsContext
  part : AffectedPart
  undertaking : Undertaking := .unknown
  initial : Option PurchaseProductConformity.Facts := none
  installation : Option InstallationAssessment := none
  instructionsElementProvider : Option String := none
  expectedUpdates : Option ExpectedPeriod := none
  updates : List UpdateRecord := []
  contractualUpdatesReviewed : Evidence := .unknown
  objectiveUpdatesReviewed : Evidence := .unknown
  declaredInstallationFailure : Option InstallationException := none
  provision : OngoingSupply := .unknown
  expectedOngoingDuration : Option ExpectedPeriod := none
  actualDelivery : Record GoodsDelivery := {}
  minimum : Option TwoYearFloor := none
  laterSnapshots : List DigitalSnapshot := []
  laterPoint : Option Tick := none
  deriving Repr

def Facts.goodsScope (f : Facts) : Guard := .all [f.context.essential, f.undertaking.binds f.context]

def Facts.theProvider (f : Facts) : Option String :=
  match f.undertaking with
  | .bySeller .yes => some f.context.sale.seller
  | .byThirdParty actor .yes => some actor
  | _ => f.instructionsElementProvider

def Facts.effectiveConsumerScope (f : Facts) (target : StatutoryScope) : StatutoryScope :=
  let original := f.context.purchase.toStatutoryScope target
  let source := original.salesWarrantiesApplyToThisComponent
  let exclusion := toEvidence (f.context.digitalDefectRoute f.part)
  let result := if !sameSale f.context.sale target.sale then .disputed else
    match exclusion, source with
    | .disputed, _ | _, .disputed => .disputed
    | .yes, .yes => .disputed
    | .yes, _ => .no
    | .unknown, .yes => .unknown
    | _, prior => prior
  { original with salesWarrantiesApplyToThisComponent := result }

def Facts.updatePeriod (f : Facts) (ref : UpdateRef) (basis : RequirementBasis) : Option Interval :=
  if !f.goodsScope.established then none else
    match f.updates.filter (fun row => row.ref == ref && row.basis == basis && (row.belongs f.context).established) with
    | [row] => match basis with
      | .contractual => row.agreedPeriod.bind (fun period => if (period.valid f.context contractualUpdatesId).established then some period.span else none)
      | .objective => f.expectedUpdates.bind (fun period => if (period.valid f.context expectedPeriodId).established then some period.span else none)
    | _ => none

def Facts.updateGroup (f : Facts) (basis : RequirementBasis) (t : Tick) : Guard :=
  let policies := f.updates.filter (fun row => row.basis == basis && row.ref.unit == f.context.unit)
  let seen := if basis == .contractual then f.contractualUpdatesReviewed else f.objectiveUpdatesReviewed
  .all [premise basis.source "Alle für das konkrete Element und den Bezugspunkt in Betracht kommenden Aktualisierungen dieser Gruppe sind überprüft"
      (if seen == .no then .unknown else seen),
    .all (policies.map fun record =>
      if (policies.filter (·.ref == record.ref)).length == 1 then record.observedCompliance f.context f.expectedUpdates t
      else premise basis.source "Mehrere Einträge zur selben Aktualisierung innerhalb einer Gruppe benötigen einen Abgleich"
        .disputed)]

def Facts.initialGate (f : Facts) (g : PurchaseProductConformity.Facts) : Guard :=
  .all [f.goodsScope, .check "Basisprüfung nach § 434 betrifft denselben Verbraucher, Kaufgegenstand und dieselbe Ware"
      (sameSale f.context.sale g.exam.sale && g.exam.setting == .consumerGoodsSale), g.exam.scope]

def Facts.initialAt (f : Facts) (source : String) (predicate : PurchaseProductConformity.Facts → Tick → Guard) : Guard :=
  match f.initial with
  | some file => .all [f.initialGate file, match file.exam.riskAt with
      | some moment => predicate file moment
      | none => unresolved source "Rechtlich erheblicher Gefahrübergang für diese Prüfung"]
  | none => .all [f.goodsScope, unresolved source "Getrennter § 434-Befund bei Gefahrübergang für genau diesen Kauf und diese Ware"]

def Facts.ordinaryQuality (f : Facts) (basis : RequirementBasis) : Guard :=
  f.initialAt (if basis == .contractual then subjectiveGoodsId else objectiveGoodsId)
    (fun evaluated _ => evaluated.classSatisfied (basis == .contractual))

def Facts.mounting (f : Facts) : Guard := f.initialAt mountingId (fun evaluated _ => evaluated.assembly.satisfied evaluated.exam)

def Facts.installAtTransition (f : Facts) : Guard :=
  f.initialAt properInstallationId (fun _ time => match f.installation with
    | some assessment => assessment.complies f.context f.theProvider time
    | none => unresolved properInstallationId "Installationsbedürftigkeit und Art der Installation der konkreten digitalen Elemente")

def Facts.initialConformity (f : Facts) : Guard := f.initialAt cumulativeId (fun checkedAt t => .all [
  checkedAt.classSatisfied true, checkedAt.classSatisfied false, checkedAt.assembly.satisfied checkedAt.exam,
  .deny checkedAt.anyWrongDelivery, f.installAtTransition, f.updateGroup .contractual t, f.updateGroup .objective t])

def Facts.updateNoLiability (f : Facts) : Guard :=
  .all [f.goodsScope, match f.declaredInstallationFailure with
  | some issue => match f.updates.filter (fun u => u.ref == issue.ref && u.basis == .objective) with
    | [record] => issue.proven record f.context f.expectedUpdates
    | [] => .all [.deny (premise noInstallationId "Alle für den konkreten Mangel relevanten gesetzlichen Updates sind ermittelt" f.objectiveUpdatesReviewed),
         unresolved noInstallationId "Gesetzliches Update für den zugeordneten Haftungsausschluss"]
    | _ => premise noInstallationId "Befunde zum konkreten gesetzlichen Update müssen abgeglichen werden" .disputed
  | none => unresolved noInstallationId "Bezeichneter, allein auf unterlassener Installation beruhender Mangel"]

def Facts.ongoingScope (f : Facts) : Guard := .all [f.goodsScope, f.provision.isOngoing]

def Facts.periodSupport (f : Facts) : Guard :=
  .all [f.ongoingScope, match f.provision with
    | .ongoingWithAgreedPeriod period => period.valid f.context continuousId
    | .ongoingWithNoAgreedDuration begins => match f.expectedOngoingDuration with
      | some p => .all [p.valid f.context indefiniteId, .check "Der erwartbare Zeitraum bezieht sich auf den festgestellten Beginn der Dauerbereitstellung"
          (p.span.starts == begins)]
      | none => unresolved indefiniteId "Objektiv erwartbare Dauer ab dem rechtlich festgestellten Beginn"
    | .singleOrSeries => .bottom
    | .ongoingWithUnclearDuration | .unknown => unresolved indefiniteId "Ob die Bereitstellungsdauer vereinbart wurde und wie lange sie andauert"
    | .disputed => premise indefiniteId "Bereitstellungsdauer ist streitig" .disputed]

def Facts.actualPeriod (f : Facts) : Option Interval :=
  if f.periodSupport.established then match f.provision with
    | .ongoingWithAgreedPeriod a => some a.span
    | .ongoingWithNoAgreedDuration _ => f.expectedOngoingDuration.map (·.span)
    | _ => none
  else none

def Facts.agreedOrExpectedCovers (f : Facts) (t : Tick) : Guard :=
  .all [f.periodSupport, match f.actualPeriod with
    | some period => .check "Bewerteter Zeitpunkt liegt im maßgeblichen Bereitstellungszeitraum" (period.contains t)
    | none => unresolved continuousLiabilityId "Rechtlich maßgeblicher Bereitstellungszeitraum für diesen Zeitpunkt"]

def Facts.minimumCovers (f : Facts) (t : Tick) : Guard :=
  .all [f.ongoingScope, f.actualDelivery.guard "Belegte Ablieferung der konkreten Ware als Fristanker der Mindestdauer" [twoYearFloorId]
    (fun delivery => .all [delivery.qualifies f.context,
      match f.minimum with
      | some floor => floor.covers f.context delivery.actual t
      | none => unresolved twoYearFloorId "Rechtlich ermitteltes Ende der zwei Jahre nach Ablieferung dieser Ware"])]

def Facts.continuousCoverage (f : Facts) (t : Tick) : Guard :=
  .all [f.ongoingScope, .check "Zeitpunkt betrifft diesen Vertrag und ist höchstens der Bezugspunkt der Fallbewertung"
      (f.context.sale.conclusion.atTime ≤ t && t ≤ f.context.now),
    .any [f.agreedOrExpectedCovers t, f.minimumCovers t]]

def Facts.laterDigitalConformity (f : Facts) (t : Tick) : Guard :=
  let relevant := f.laterSnapshots.filter (fun s => s.ref == f.context.unit && s.span.wellFormed && s.span.contains t &&
    s.span.endsBefore ≤ f.context.now + 1)
  let usable := relevant.filter (·.representativeForExtent == .yes)
  let entries := usable.map (·.conformity)
  let result := if entries.any (·.established) && entries.any (·.established false) then
      premise continuousLiabilityId "Für dasselbe digitale Element und dieselbe Zeit liegen widersprechende Qualitätsbelege vor" .disputed
    else match entries with
      | [] =>
        if relevant.any (·.representativeForExtent == .disputed) then
          premise continuousLiabilityId "Repräsentativität der digitalen Zustandsprobe für diesen Umfang ist streitig" .disputed
        else unresolved continuousLiabilityId "Repräsentativer Qualitätsbefund für das konkrete digitale Element zu diesem Zeitpunkt"
      | _ => if entries.any (·.established false) then .deny (.any (entries.map Guard.deny)) else .any entries
  .all [result, f.updateGroup .contractual t, f.updateGroup .objective t]

def Facts.conformityInReviewedUpdateScope (f : Facts) : Guard :=
  .all [f.initialConformity, f.updateGroup .contractual f.context.now, f.updateGroup .objective f.context.now]

def Facts.rules (f : Facts) : List (Branch String) :=
  let c := f.context
  let element := c.digital.product.id
  let subject := c.sale.subject
  let initialTime := f.initial.bind (·.exam.riskAt)
  let later (source : String) (k : Tick → Guard) := match f.laterPoint with
    | some point => k point
    | none => unresolved source "Rechtlich erheblicher späterer Prüfungszeitpunkt"
  let ongoingInScope := later continuousLiabilityId f.continuousCoverage
  let applicableUpdates := f.updates.filter (·.ref.unit == c.unit)
  let updateKeys := (applicableUpdates.map (fun entry => (entry.ref, entry.basis))).eraseDups
  c.routingRules f.part ++ [
    finding "special-goods-with-essential-digital-elements" subject
      "Die Sonderregeln für Waren mit digitalen Elementen gelten im geprüften Kauf mit geschuldeter Bereitstellung"
      [essentialGoodsId] f.goodsScope,
    finding "doubt-includes-sellers-digital-undertaking" element "Die gesetzliche Zweifelsregel ordnet die digitale Bereitstellung der Verpflichtung des Verkäufers zu"
      [doubtId] (f.undertaking.doubtRule c),
    finding "goods-subjective-434-requirements-met" subject "Die Kaufprüfung trägt die subjektiven Anforderungen des § 434 Absatz 2 bei Gefahrübergang"
      [subjectiveGoodsId] (f.ordinaryQuality .contractual) initialTime,
    finding "goods-objective-434-requirements-met" subject "Die Kaufprüfung trägt die objektiven Anforderungen des § 434 Absatz 3 bei Gefahrübergang"
      [objectiveGoodsId] (f.ordinaryQuality .objective) initialTime,
    finding "goods-mounting-434-requirements-met" subject "Die Kaufsache entspricht den einschlägigen Montageanforderungen nach § 434 Absatz 4"
      [mountingId] f.mounting initialTime,
    finding "proper-digital-installation" element "Die erforderliche digitale Installation wurde sachgemäß vorgenommen"
      [properInstallationId] (f.initialAt properInstallationId (fun _ time => match f.installation with
        | some inspected => .all [inspected.known c time, premise properInstallationId "Installation erforderlich" inspected.installationRequired, inspected.proper]
        | none => unresolved properInstallationId "Konkrete sachgemäße Installation")) initialTime,
    finding "improper-installation-still-conforms" element "Keine der beiden gesetzlich bezeichneten Fehlerursachen liegt bei dieser unsachgemäßen Installation vor"
      [wrongInstallationId] (f.initialAt wrongInstallationId (fun _ time => match f.installation with
        | some inspected => .all [inspected.known c time, premise wrongInstallationId "Installation erforderlich" inspected.installationRequired,
            inspected.improperButConforming c f.theProvider time]
        | none => unresolved wrongInstallationId "Konkrete unsachgemäße Installation und deren Ursachen")) initialTime,
    finding "cumulative-goods-conformity-at-risk" subject "Die Ware entspricht den kumulativ einschlägigen Anforderungen zum Zeitpunkt des Gefahrübergangs"
      [cumulativeId] f.initialConformity initialTime,
    finding "goods-conforming-in-reviewed-update-scope" subject
      "Für die geprüften Anforderungen bei Gefahrübergang und die bis zur Bewertung einschlägigen Aktualisierungspflichten ist Konformität gestützt"
      [cumulativeId] f.conformityInReviewedUpdateScope (some c.now),
    finding "goods-defective-at-risk" subject "Eine der erforderlichen Eigenschaften der Sache mit digitalen Elementen fehlt beim Gefahrübergang"
      [cumulativeId] (f.initialAt cumulativeId (fun _ _ => .deny f.initialConformity)) initialTime,
    finding "expected-update-period-established" element "Die erwartbare Dauer der gesetzlichen Aktualisierungspflicht ist bestimmt"
      [expectedPeriodId] (.all [f.goodsScope, match f.expectedUpdates with
        | some period => period.valid c expectedPeriodId
        | none => unresolved expectedPeriodId "Objektiv erwartbare Aktualisierungsdauer des konkreten Geräts"]),
    finding "initial-update-installation-liability-exception" (f.declaredInstallationFailure.elim element (·.defect))
      "Für den konkret durch unterlassene Installation bedingten Mangel haftet der Unternehmer nach § 475b Absatz 5 unter den belegten Voraussetzungen nicht"
      [noInstallationId, warningId, faultlessInstructionsId] f.updateNoLiability (f.declaredInstallationFailure.map (·.assessedAt)),
    finding "continuing-digital-provision-agreed" element "Dauerhafte digitale Bereitstellung ist im Erwerbsvertrag vereinbart"
      [continuousId] f.ongoingScope,
    finding "expected-term-fills-expressly-missing-duration" element "Für die vereinbarte Dauerbereitstellung ohne bestimmte Laufzeit gilt der objektiv erwartbare Zeitraum entsprechend"
      [indefiniteId] (.all [f.periodSupport, match f.provision with
        | .ongoingWithNoAgreedDuration _ => .top
        | .ongoingWithUnclearDuration | .unknown => unresolved indefiniteId "Fehlen einer vertraglich bestimmten Dauer"
        | _ => .bottom]),
    finding "digital-liability-within-agreed-or-expected-period" element "Geprüfter Zeitpunkt liegt in der gesetzlichen Haftungsdauer des vereinbarten oder entsprechenden Bereitstellungszeitraums"
      [continuousLiabilityId] (later continuousLiabilityId f.agreedOrExpectedCovers) f.laterPoint,
    finding "two-year-digital-liability-floor-applies" element "Die zweijährige Mindestdauer ab Ablieferung gerade dieser Ware erfasst den Prüfzeitpunkt"
      [twoYearFloorId] (later twoYearFloorId f.minimumCovers) f.laterPoint,
    finding "digital-elements-conform-during-provision" element "Die digitalen Elemente erfüllen die einschlägigen Anforderungen im konkret ausgewerteten Zeitraum"
      [continuousLiabilityId] (.all [ongoingInScope, later continuousLiabilityId f.laterDigitalConformity]) f.laterPoint,
    finding "digital-elements-defective-during-provision" element "Die bezeichnete Beeinträchtigung der digitalen Elemente liegt im Fenster des § 475c Absatz 2"
      [continuousLiabilityId, twoYearFloorId] (.all [ongoingInScope, later continuousLiabilityId (fun t => .deny (f.laterDigitalConformity t))]) f.laterPoint] ++
  updateKeys.flatMap fun (reference, basis) =>
    let source := basis.source
    match applicableUpdates.filter (fun entry => entry.ref == reference && entry.basis == basis) with
    | [update] =>
      let t := c.now
      let required := Guard.all [f.goodsScope, update.required c f.expectedUpdates t]
      let provision := update.provisionCompliesThrough t
      let information := update.informationCompliesThrough t
      let objective := Guard.all [required, .check "Gesetzliche Information ist für eine objektiv notwendige Aktualisierung geschuldet" (update.basis == .objective)]
      [finding "update-duty-for-specific-element" update.ref.id "Gerade diese Aktualisierung ist im einschlägigen Zeitraum geschuldet" [source] required
          (some update.becameRelevant.atTime),
       finding "goods-defect-from-update-breach" update.ref.id
          "Die festgestellte Verletzung der einschlägigen Aktualisierungs- oder Informationspflicht begründet einen Sachmangel der bezeichneten Ware"
          [cumulativeId, source] (.all [required, .any [.deny provision, .all [objective, .deny information]]]),
       finding "specific-update-duty-breached" update.ref.id "Die konkret erforderliche und fällige Aktualisierung wurde bis zur maßgeblichen Zeit nicht ordnungsgemäß bereitgestellt"
          [source] (.all [required, .deny provision]),
       finding "specific-update-actually-provided" update.ref.id "Die konkret geschuldete Aktualisierung wurde dem Verbraucher bereitgestellt"
          [source] (.all [required, update.availableBy t source]) (update.releases.selected.map (·.transmission.event.atTime)),
       finding "specific-update-information-required" update.ref.id "Unternehmer muss den Verbraucher über die konkrete gesetzliche Aktualisierung informieren"
          [updateInformationId] objective,
       finding "specific-update-information-missing-after-deadline" update.ref.id "Bei dieser gesetzlichen Aktualisierung fehlt die erforderliche Unterrichtung nach ihrem rechtlich bestimmten Fälligkeitszeitpunkt"
          [updateInformationId] (.all [objective, .deny information]),
       finding "specific-update-information-observed" update.ref.id "Der Verbraucher wurde über die konkrete und gesetzlich erforderliche Aktualisierung informiert"
          [updateInformationId] (.all [objective, update.informedBy t false]) (update.notices.selected.map (·.event.atTime))]
    | _ => [finding "same-update-evidence-disputed" reference.id "Die Einträge für dasselbe Update und denselben Pflichtgrund sind abzugleichen"
      [source] (.all [f.goodsScope, premise source "Mehrere Einträge zur selben Aktualisierung innerhalb einer Gruppe benötigen einen Abgleich" .disputed])]

def state (findings : List (Branch String)) (id : String) : Option Evidence :=
  (findings.find? (·.id == id)).map (fun finding => toEvidence finding.guard)

theorem other_delivery_does_not_decide_two_year_floor (floor : TwoYearFloor) (f : GoodsContext)
    (handover : DatedOccurrence) (t : Tick) (different : (floor.deliveryEvent == handover.occurrence.name) = false) :
    (floor.covers f handover t).established = false ∧ (floor.covers f handover t).established false = false := by
  simp [TwoYearFloor.covers, different, unresolved, premise, Guard.fact, Guard.established]


namespace Examples
open DigitalProductScope (LinkedThing)
open PurchaseProductConformity (AtRisk Attribute Assembly)

private def noEvent : Record α := ⟨none, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def occurred (name : String) (t : Tick) : Occurrence := ⟨name, t, .yes⟩
private def day (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) (label : String) : DatedOccurrence :=
  let stamp : AvoidanceGrounds.Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip y m d, 0⟩
  ⟨⟨label, stamp.tick?.getD 0, .yes⟩, stamp, .yes⟩
private def tick (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Tick :=
  (day y m d "Kalendertag der Fallakte").occurrence.atTime
private def consumer := "Mina"
private def seller := "Netzkauf B"
private def provider := "Systembetrieb R"
private def thing := "Router R-7"
private def product := "Netzsteuerung R"
private def closing := day 2026 11 3 "Kaufvertrag Netzzugang"
private def risk := tick 2026 11 5
private def delivery := day 2026 11 6 "Router der Verbraucherin abgeliefert"
private def now := tick 2030 11 30
private def sale : Sale := ⟨"Vertrag Router", seller, consumer, thing, closing.occurrence, now, .yes, .no⟩
private def retailer : ConsumerGoodsDelivery.Facts := {
  sale, roles := ⟨sale.id, consumer, seller, sale.conclusion.atTime, .yes, .yes, .given .yes, .given .yes, .yes⟩,
  movableThing := .yes, soldUnderEnforcementOrOtherJudicialMeasures := .no, auction := .nonAuction }
private def relation : LinkedThing := {
  id := thing, relation := .connected, contractIsSaleOfGoods := .yes, thingCanFunctionWithoutProduct := .no,
  whichDigitalSupplySellerOwesIsInDoubt := .yes, thingAlsoCoveredByThisContract := .yes }
private def digital : DigitalContext := {
  contract := retailer.roles, asOf := now,
  product := {
    id := product
    kind := .service { enablesProcessing := .yes }
    objectOfPromisedSupplyByTrader := .yes
    carrier := .noPhysicalCarrier }
  price := .monetary
  transition := .contractFrom2022
  linked := .linked relation
  exceptions := {
    telecommunications := .notTelecom, treatmentUnder630a := .no, gambling := { gamblingService := .no }, financialService := .no,
    software := { provisionOfSoftware := .no }, publicEvent := { toThePublic := .no }, informationWithinReferencedIwg := .no } }
private def context : GoodsContext := ⟨retailer, some closing, digital, none⟩
private def unit := context.unit
private def riskRecord : AtRisk := ⟨sale.id, thing, risk⟩
private def examination : Examination := ⟨sale, some closing.calendar.day, .yes, some risk, .yes, .yes, .consumerGoodsSale⟩
private def originalPromise : Attribute := ⟨"vereinbarte Netzfunktionen", .agreedFunctionality, riskRecord, .yes, .yes⟩
private def ordinaryUse : Attribute := ⟨"gewöhnliche Netzfunktion", .ordinaryUse, riskRecord, .yes, .yes⟩
private def ordinaryQuality : Attribute := ⟨"übliche Gerätesicherheit", .safety, riskRecord, .yes, .yes⟩
private def mounted : Assembly := ⟨riskRecord, .yes, .yes, .yes, .no, .no⟩
private def standardMerits : PurchaseProductConformity.Facts := {
  exam := examination, subjective := [originalPromise], subjectiveReviewComplete := .yes, ordinary := ordinaryUse,
  objective := [ordinaryQuality], objectiveReviewComplete := .yes, deviationReviewComplete := .yes, assembly := mounted, deliveryReviewComplete := .yes }
private def installed : InstallationAssessment := ⟨unit, risk, .yes, .proper, .no, noEvent⟩
private def basic : Facts := {
  context, part := .thing, undertaking := .byThirdParty provider .yes, initial := some standardMerits, installation := some installed,
  contractualUpdatesReviewed := .yes, objectiveUpdatesReviewed := .yes, provision := .singleOrSeries, actualDelivery := noEvent }
private def bindLink (entry : LinkedThing) : Facts := { basic with context := { context with digital := { digital with linked := .linked entry } } }
private def digitalChunk := { (bindLink { relation with thingCanFunctionWithoutProduct := .yes }) with part := .digital product }
private def sameHardware := { digitalChunk with part := .thing }
private def unrelatedChunk := { (bindLink { relation with
  thingCanFunctionWithoutProduct := .yes, thingAlsoCoveredByThisContract := .no }) with part := .digital product }
private def doubtfulFunction := { (bindLink { relation with thingCanFunctionWithoutProduct := .unknown }) with part := .digital product }
private def differentThing := { (bindLink { relation with id := "Fremder Speicher", thingCanFunctionWithoutProduct := .yes }) with part := .digital product }
private def physical (sole : Bool) : Facts :=
  let kind := if sole then DigitalProductScope.Carrier.carriesOnlyThisContent else .independentFunctions
  let carrierSale := { sale with id := "Kauf Datenträger", thing := "Digitale Archiv-DVD" }
  let parties := { retailer.roles with id := carrierSale.id }
  { basic with
    context := {
      purchase := { retailer with sale := carrierSale, roles := parties }
      conclusion := some closing
      digital := { digital with contract := parties, linked := .independent, product := {
        id := "Archivmaterial", kind := .content ⟨.yes, .yes⟩, carrier := kind, objectOfPromisedSupplyByTrader := .yes } }
      physicalCarrier := some carrierSale.thing }
    part := .physicalCarrier carrierSale.thing, undertaking := .expresslyExcluded, initial := none, installation := none }
private def soleCarrier := physical true
private def otherCarrierFunction := physical false
private def explicitSelf := { basic with undertaking := .bySeller .yes }
private def doubt := { basic with undertaking := .legallyDoubtful, instructionsElementProvider := some provider }
private def actualNoDuty := { basic with undertaking := .expresslyExcluded }
private def unknownDuty := { basic with undertaking := .unknown }
private def oldSale (date : DatedOccurrence) : Facts :=
  let purchase := { retailer with sale := { sale with conclusion := date.occurrence }, roles := { retailer.roles with atTime := date.occurrence.atTime } }
  let specialDate := if date.occurrence.atTime < tick 2022 1 1 then DigitalProductScope.Transition.earlierContract .no else .contractFrom2022
  { basic with
    initial := none, installation := none
    context := { context with purchase, conclusion := some date, digital := { digital with contract := purchase.roles, transition := specialDate } } }
private def before2022 := oldSale (day 2021 12 31 "Kauf vor früherem Stichtag")
private def beforeRepairAct := oldSale (day 2026 7 30 "Kauf vor Geltung der aktuellen Reparaturneuregelungen")
private def currentBoundary := oldSale (day 2026 7 31 "Kauf am Stichtag der aktuellen Reparaturneuregelungen")
private def wrongRisk := { basic with installation := some { installed with observationTime := delivery.occurrence.atTime } }
private def defectiveMounting : Facts := { basic with initial := some { standardMerits with assembly := {
  mounted with isProper := .no, dueToWrongAssemblyBySellerOrTheirAuxiliary := .yes } } }
private def deficientSubjective : Facts := { basic with initial := some { standardMerits with subjective := [{ originalPromise with metAtRisk := .no }] } }
private def deficientObjective : Facts := { basic with initial := some { standardMerits with objective := [{ ordinaryQuality with metAtRisk := .no }] } }
private def notInstalledYet : Facts := { basic with installation := some { installed with method := .unknown } }
private def installationNotNeeded : Facts := { basic with installation := some { installed with installationRequired := .no, method := .unknown } }
private def badNeutral : InstallationAssessment := { installed with method := .improper }
private def independentInstallation : Facts := { basic with installation := some badNeutral }
private def sellerCausedInstallation : Facts := { basic with installation := some { badNeutral with sellerInstallationCausedImpropriety := .yes } }
private def providerInstruction : InstructionCause := ⟨unit, thing, .elementProvider provider,
  occurred "Falsche Anleitung des Digitalbereitstellers" (tick 2026 11 4), .yes, .yes, .yes⟩
private def providerCause : Facts := { basic with installation := some { badNeutral with instructionCause := recorded providerInstruction } }
private def unrelatedInstruction : Facts := { basic with installation := some { badNeutral with instructionCause := recorded { providerInstruction with origin := .other } } }
private def supplierIdentityOpen : Facts := { doubt with instructionsElementProvider := none, installation := some {
  badNeutral with instructionCause := recorded providerInstruction } }

private def upgradeRef : UpdateRef := ⟨unit, "Vertragliches Upgrade M"⟩
private def safetyRef : UpdateRef := ⟨unit, "Sicherheitsupdate A"⟩
private def updateExpectation : ExpectedPeriod := ⟨unit, ⟨delivery.occurrence.atTime, tick 2029 11 6⟩, .yes, .yes, .yes⟩
private def promisedDuration : ContractPeriod := ⟨unit, ⟨delivery.occurrence.atTime, tick 2028 11 6⟩, .yes⟩
private def onTime : LastAllowed := ⟨some (tick 2026 11 20), .yes⟩
private def releaseAt (u : UpdateRef) (t : Tick) : GoodsUpdateRelease :=
  ⟨⟨u, occurred "Update für genau diese Verbraucherin verfügbar" t, .yes⟩, .yes⟩
private def warningAt (u : UpdateRef) (t : Tick) : UpdateNotice := ⟨u, occurred "Über Update informiert" t, .yes, .yes⟩
private def upgrade : UpdateRecord := {
  ref := upgradeRef, feature := "Vereinbartes Funktionsupgrade", basis := .contractual, becameRelevant := occurred "Upgrade ist rechtlich geschuldet" (tick 2026 11 12),
  requiredOrAgreed := .yes, agreedPeriod := some promisedDuration, lastProvision := onTime,
  releases := noEvent, notices := noEvent, deviation := noEvent }
private def security : UpdateRecord := {
  ref := safetyRef, feature := "Erhaltung sicherer Netzsteuerung", basis := .objective, becameRelevant := occurred "Konkreter Aktualisierungsbedarf" (tick 2026 11 12),
  requiredOrAgreed := .yes, lastProvision := onTime, lastInformation := onTime,
  releases := recorded (releaseAt safetyRef (tick 2026 11 14)), notices := recorded (warningAt safetyRef (tick 2026 11 16)), deviation := noEvent }
private def utility (row : UpdateRecord) : Facts := { basic with updates := [row], expectedUpdates := some updateExpectation }
private def missedUpgrade := utility upgrade
private def agreedUpgradeDelivered := utility { upgrade with releases := recorded (releaseAt upgradeRef (tick 2026 11 14)) }
private def tooLateUpgrade := utility { upgrade with releases := recorded (releaseAt upgradeRef (tick 2026 11 21)) }
private def defectiveUpgrade := utility { upgrade with releases := recorded { (releaseAt upgradeRef (tick 2026 11 14)) with sufficientUpdateForThisDuty := .no } }
private def securityComplies := utility security
private def unnotifiedUpdate := utility { security with notices := noEvent }
private def irrelevantUpgrade := utility { security with requiredOrAgreed := .no }
private def uncertainInformation := utility { security with notices := {} }
private def uncertainExpectedPeriod := { securityComplies with expectedUpdates := some {
  updateExpectation with considersCircumstancesAndKindOfContract := .unknown } }
private def anotherGoodsUpdate : UpdateRecord := { security with
  ref := { safetyRef with unit := { unit with item := "Anderer Router" } }
  releases := noEvent
  notices := noEvent }
private def foreignDuplicates : Facts := { securityComplies with updates := [security, anotherGoodsUpdate, anotherGoodsUpdate] }
private def localDuplicates : Facts := { securityComplies with updates := [security, { security with releases := noEvent }] }
private def excludedUpdateScope : Facts := { securityComplies with undertaking := .expresslyExcluded }
private def validDeviation : UpdateDeviation := {
  ref := safetyRef, feature := security.feature, seller, consumer,
  disclosure := (day 2026 11 2 "Besonderer Hinweis auf genau dieses Merkmal").occurrence,
  consumerDeclaration := closing.occurrence, agreement := (day 2026 11 3 "Gesonderte ausdrückliche Abrede zum Update").occurrence,
  informedSpecifically := .yes, expresslyAgreed := .yes, separatelyAgreed := .yes, noOtherLegalObstacle := .yes }
private def waivedUpdate := utility { security with releases := noEvent, deviation := recorded validDeviation }
private def wrongDeviation := utility { security with releases := noEvent, deviation := recorded { validDeviation with feature := "Anderes Update-Merkmal" } }
private def lateDeviation := utility { security with releases := noEvent, deviation := recorded { validDeviation with disclosure := closing.occurrence } }
private def inseparateDeviation := utility { security with releases := noEvent, deviation := recorded { validDeviation with separatelyAgreed := .no } }
private def nonInstallation : InstallationException := {
  ref := safetyRef, defect := "Schutzfunktion nach unterlassener Installation fehlt", assessedAt := tick 2026 12 3, exactDeficiencyObserved := .yes,
  reasonableEnd := ⟨some (tick 2026 11 28), .yes⟩, installed := noEvent, onlyDueToAbsence := .yes,
  failureCausedByBadProvidedInstructions := .no, warningAttributableToSeller := .yes }
private def liabilityException : Facts := { securityComplies with declaredInstallationFailure := some nonInstallation }
private def liabilityNoWarning : Facts := { liabilityException with updates := [{ security with notices := recorded {
  (warningAt safetyRef (tick 2026 11 16)) with informedAboutConsequencesOfNotInstalling := .no } }] }
private def liabilityWarningNotAttributed : Facts := { liabilityException with declaredInstallationFailure := some { nonInstallation with warningAttributableToSeller := .no } }
private def liabilityNoSupply : Facts := { liabilityException with updates := [{ security with releases := noEvent }] }
private def liabilityNotSole : Facts := { liabilityException with declaredInstallationFailure := some { nonInstallation with onlyDueToAbsence := .no } }
private def liabilityBadInstructions : Facts := { liabilityException with declaredInstallationFailure := some { nonInstallation with failureCausedByBadProvidedInstructions := .yes } }
private def liabilityStillTime : Facts := { liabilityException with declaredInstallationFailure := some { nonInstallation with assessedAt := tick 2026 11 22 } }
private def liabilityAlreadyInstalled : Facts := { liabilityException with declaredInstallationFailure := some {
  nonInstallation with
  installed := recorded ⟨safetyRef, (day 2026 11 18 "Update installiert").occurrence, .yes⟩ } }
private def liabilityExcuseNoOtherDefectHealed : Facts := { liabilityException with initial := defectiveMounting.initial }

private def delivered : GoodsDelivery := ⟨sale.id, thing, consumer, delivery, .yes⟩
private def floor : TwoYearFloor := ⟨unit, delivery.occurrence.name, delivery.occurrence.atTime, tick 2028 11 7, .yes⟩
private def endShort := tick 2027 11 6
private def endLong := tick 2029 11 6
private def periodUntil (last : Tick) : ContractPeriod := ⟨unit, ⟨delivery.occurrence.atTime, last⟩, .yes⟩
private def laterCase (time : Tick) (digitalConforms : Evidence) (length : Tick) : Facts := {
  basic with
  provision := .ongoingWithAgreedPeriod (periodUntil length)
  actualDelivery := recorded delivered
  minimum := some floor
  laterPoint := some time
  laterSnapshots := [⟨unit, ⟨time, time + 1⟩, .yes, digitalConforms, .yes, .yes, .yes⟩] }
private def maintained := laterCase (tick 2027 4 3) .yes endShort
private def minimumExtends := laterCase (tick 2028 2 10) .no endShort
private def minimumLast := laterCase (tick 2028 11 6) .no endShort
private def minimumPast := laterCase (tick 2028 11 7) .no endShort
private def riskIsNotAblieferung : Facts := { minimumLast with minimum := some { floor with deliveredAt := risk, endsBefore := tick 2028 11 6 } }
private def actualDeliveryMissing : Facts := { minimumExtends with actualDelivery := {} }
private def longerAgreement := laterCase (tick 2029 6 3) .no endLong
private def longerAgreementConforms := laterCase (tick 2029 6 3) .yes endLong
private def independentHardwareFailure : Facts := { longerAgreementConforms with initial := defectiveMounting.initial }
private def snapshotWrongUnit : Facts := { minimumExtends with laterSnapshots := [⟨{ unit with product := "Fremde Software" },
  ⟨tick 2028 2 10, tick 2028 2 10 + 1⟩, .yes, .no, .yes, .yes, .yes⟩] }
private def snapshotDisputed : Facts := { minimumExtends with laterSnapshots := minimumExtends.laterSnapshots ++
  [⟨unit, ⟨tick 2028 2 10, tick 2028 2 10 + 1⟩, .yes, .yes, .yes, .yes, .yes⟩] }
private def snapshotExtentDisputed : Facts := { minimumExtends with
  laterSnapshots := minimumExtends.laterSnapshots.map (fun entry => { entry with representativeForExtent := .disputed }) }
private def withoutAgreedPeriod : Facts := {
  longerAgreement with
  provision := .ongoingWithNoAgreedDuration delivery.occurrence.atTime
  expectedOngoingDuration := some ⟨unit, ⟨delivery.occurrence.atTime, endLong⟩, .yes, .yes, .yes⟩ }
private def agreementDurationUnknown : Facts := { withoutAgreedPeriod with provision := .ongoingWithUnclearDuration }
private def expectedDurationUnknown : Facts := { withoutAgreedPeriod with expectedOngoingDuration := none }
private def unavailableFloorDuringLongerAgreedDuration : Facts := { longerAgreement with minimum := none }
private def simpleDigitalSupplyNotLongTerm : Facts := { minimumExtends with provision := .singleOrSeries }

private def answer (f : Facts) := state f.rules
private def answerUpdate (f : Facts) (id : String) := state (f.rules.filter (·.subject == id))
private def resultTime (f : Facts) (id : String) : Option Tick := (f.rules.find? (·.id == id)).bind Branch.eventAt

set_option maxRecDepth 4096
set_option maxHeartbeats 6500000

theorem carrier_displacement_and_delivery_time_are_separate :
    answer soleCarrier "carrier-defect-purchase-rules-displaced" = some .yes ∧
    answer soleCarrier "digital-subtitle-applies-to-carrier-defect-route" = some .yes ∧
    answer soleCarrier "buying-delivery-and-time-rules-excluded-for-digital-part" = some .no ∧
    answer soleCarrier "carrier-digital-delivery-provisions-excluded" = some .yes ∧
    (soleCarrier.context.displaces soleCarrier.part .consumerRemedies475FourToSeven).established = true ∧
    (soleCarrier.context.displaces soleCarrier.part .handover433OneFirstSentence).established false = true ∧
    answer otherCarrierFunction "carrier-defect-purchase-rules-displaced" = some .no := by decide

theorem substitution_is_limited_to_the_actual_nonessential_digital_portion :
    answer digitalChunk "buying-delivery-and-time-rules-excluded-for-digital-part" = some .yes ∧
    answer digitalChunk "digital-subtitle-substituted-for-nonessential-part" = some .yes ∧
    answer sameHardware "buying-defect-rules-excluded-for-digital-part" = some .no ∧
    answer unrelatedChunk "buying-defect-rules-excluded-for-digital-part" = some .no ∧
    answer doubtfulFunction "digital-subtitle-substituted-for-nonessential-part" = some .unknown ∧
    answer differentThing "buying-defect-rules-excluded-for-digital-part" = some .no := by decide

theorem separate_warranty_file_is_not_overwritten :
    (digitalChunk.effectiveConsumerScope ⟨sale, some closing, .yes, .yes⟩).salesWarrantiesApplyToThisComponent = .disputed ∧
    (digitalChunk.effectiveConsumerScope ⟨sale, some closing, .yes, .unknown⟩).salesWarrantiesApplyToThisComponent = .no ∧
    (sameHardware.effectiveConsumerScope ⟨sale, some closing, .yes, .yes⟩).salesWarrantiesApplyToThisComponent = .yes := by decide

theorem essential_element_depends_on_this_sale_and_undertaking :
    answer basic "special-goods-with-essential-digital-elements" = some .yes ∧
    answer explicitSelf "special-goods-with-essential-digital-elements" = some .yes ∧
    answer doubt "doubt-includes-sellers-digital-undertaking" = some .yes ∧
    answer doubt "special-goods-with-essential-digital-elements" = some .yes ∧
    answer actualNoDuty "special-goods-with-essential-digital-elements" = some .no ∧
    answer unknownDuty "special-goods-with-essential-digital-elements" = some .unknown ∧
    answer before2022 "special-goods-with-essential-digital-elements" = some .no ∧
    answer beforeRepairAct "special-goods-with-essential-digital-elements" = some .no ∧
    answer currentBoundary "special-goods-with-essential-digital-elements" = some .yes := by decide

theorem all_initial_quality_groups_and_reference_matter :
    answer basic "cumulative-goods-conformity-at-risk" = some .yes ∧
    answer basic "goods-subjective-434-requirements-met" = some .yes ∧
    answer basic "goods-objective-434-requirements-met" = some .yes ∧
    answer basic "goods-mounting-434-requirements-met" = some .yes ∧
    answer basic "proper-digital-installation" = some .yes ∧
    resultTime basic "cumulative-goods-conformity-at-risk" = some risk ∧
    answer deficientSubjective "goods-defective-at-risk" = some .yes ∧
    answer deficientObjective "goods-defective-at-risk" = some .yes ∧
    answer defectiveMounting "goods-defective-at-risk" = some .yes ∧
    answer wrongRisk "goods-defective-at-risk" = some .unknown ∧
    answer installationNotNeeded "cumulative-goods-conformity-at-risk" = some .yes := by decide

theorem improperly_installed_element_requires_both_causes_to_be_absent :
    answer independentInstallation "improper-installation-still-conforms" = some .yes ∧
    answer independentInstallation "cumulative-goods-conformity-at-risk" = some .yes ∧
    answer sellerCausedInstallation "goods-defective-at-risk" = some .yes ∧
    answer providerCause "goods-defective-at-risk" = some .yes ∧
    answer unrelatedInstruction "improper-installation-still-conforms" = some .yes ∧
    answer supplierIdentityOpen "goods-defective-at-risk" = some .unknown ∧
    answer notInstalledYet "cumulative-goods-conformity-at-risk" = some .unknown := by decide

theorem contractual_updates_remain_relevant_after_initial_risk :
    answer missedUpgrade "cumulative-goods-conformity-at-risk" = some .yes ∧
    answerUpdate missedUpgrade upgradeRef.id "update-duty-for-specific-element" = some .yes ∧
    answerUpdate missedUpgrade upgradeRef.id "specific-update-duty-breached" = some .yes ∧
    answerUpdate missedUpgrade upgradeRef.id "goods-defect-from-update-breach" = some .yes ∧
    answer missedUpgrade "goods-conforming-in-reviewed-update-scope" = some .no ∧
    answerUpdate tooLateUpgrade upgradeRef.id "specific-update-duty-breached" = some .yes ∧
    answerUpdate defectiveUpgrade upgradeRef.id "specific-update-duty-breached" = some .yes ∧
    answerUpdate agreedUpgradeDelivered upgradeRef.id "specific-update-actually-provided" = some .yes ∧
    answerUpdate agreedUpgradeDelivered upgradeRef.id "specific-update-duty-breached" = some .no ∧
    (missedUpgrade.updatePeriod upgradeRef .contractual == some promisedDuration.span) = true := by decide

theorem necessary_update_and_consumer_information_are_distinct :
    answer securityComplies "expected-update-period-established" = some .yes ∧
    answerUpdate securityComplies safetyRef.id "specific-update-information-required" = some .yes ∧
    answerUpdate securityComplies safetyRef.id "specific-update-information-observed" = some .yes ∧
    answerUpdate unnotifiedUpdate safetyRef.id "specific-update-actually-provided" = some .yes ∧
    answerUpdate unnotifiedUpdate safetyRef.id "specific-update-information-missing-after-deadline" = some .yes ∧
    answerUpdate unnotifiedUpdate safetyRef.id "goods-defect-from-update-breach" = some .yes ∧
    answerUpdate irrelevantUpgrade safetyRef.id "update-duty-for-specific-element" = some .no ∧
    answerUpdate uncertainInformation safetyRef.id "specific-update-information-missing-after-deadline" = some .unknown ∧
    answerUpdate uncertainExpectedPeriod safetyRef.id "specific-update-information-required" = some .unknown ∧
    (securityComplies.updatePeriod safetyRef .objective == some updateExpectation.span) = true := by decide

theorem update_period_and_duplicate_evidence_are_scoped_to_the_same_element :
    (foreignDuplicates.updatePeriod safetyRef .objective == some updateExpectation.span) = true ∧
    (foreignDuplicates.updatePeriod anotherGoodsUpdate.ref .objective).isNone = true ∧
    (excludedUpdateScope.updatePeriod safetyRef .objective).isNone = true ∧
    (localDuplicates.updatePeriod safetyRef .objective).isNone = true ∧
    answer foreignDuplicates "goods-conforming-in-reviewed-update-scope" = some .yes ∧
    answer localDuplicates "goods-conforming-in-reviewed-update-scope" = some .disputed ∧
    answerUpdate localDuplicates safetyRef.id "specific-update-actually-provided" = none ∧
    answerUpdate localDuplicates safetyRef.id "same-update-evidence-disputed" = some .disputed := by decide

theorem objective_update_deviation_needs_particular_prior_and_separate_agreement :
    answerUpdate waivedUpdate safetyRef.id "update-duty-for-specific-element" = some .no ∧
    answerUpdate wrongDeviation safetyRef.id "update-duty-for-specific-element" = some .yes ∧
    answerUpdate lateDeviation safetyRef.id "update-duty-for-specific-element" = some .yes ∧
    answerUpdate inseparateDeviation safetyRef.id "update-duty-for-specific-element" = some .yes := by decide

theorem update_installation_exception_is_limited_to_its_specific_defect :
    answer liabilityException "initial-update-installation-liability-exception" = some .yes ∧
    answer liabilityNoWarning "initial-update-installation-liability-exception" = some .no ∧
    answer liabilityWarningNotAttributed "initial-update-installation-liability-exception" = some .no ∧
    answer liabilityNoSupply "initial-update-installation-liability-exception" = some .no ∧
    answer liabilityNotSole "initial-update-installation-liability-exception" = some .no ∧
    answer liabilityBadInstructions "initial-update-installation-liability-exception" = some .no ∧
    answer liabilityStillTime "initial-update-installation-liability-exception" = some .no ∧
    answer liabilityAlreadyInstalled "initial-update-installation-liability-exception" = some .no ∧
    answer liabilityExcuseNoOtherDefectHealed "goods-defective-at-risk" = some .yes ∧
    answer liabilityExcuseNoOtherDefectHealed "initial-update-installation-liability-exception" = some .yes := by decide

theorem continuing_supply_without_agreed_length_differs_from_unknown_terms :
    answer withoutAgreedPeriod "continuing-digital-provision-agreed" = some .yes ∧
    answer withoutAgreedPeriod "expected-term-fills-expressly-missing-duration" = some .yes ∧
    (withoutAgreedPeriod.actualPeriod == some (periodUntil endLong).span) = true ∧
    answer agreementDurationUnknown "expected-term-fills-expressly-missing-duration" = some .unknown ∧
    answer expectedDurationUnknown "expected-term-fills-expressly-missing-duration" = some .unknown ∧
    answer simpleDigitalSupplyNotLongTerm "continuing-digital-provision-agreed" = some .no := by decide

theorem two_year_protection_runs_from_delivery_of_the_goods :
    (Deadlines.evaluate .statute (.period delivery.calendar.day .event (.years 2) .other)).lastDay? =
      some (day 2028 11 6 "Gesetzlicher letzter Kalendertag nach Ereignisfrist").calendar.day ∧
    answer minimumExtends "digital-liability-within-agreed-or-expected-period" = some .no ∧
    answer minimumExtends "two-year-digital-liability-floor-applies" = some .yes ∧
    answer minimumExtends "digital-elements-defective-during-provision" = some .yes ∧
    answer minimumLast "two-year-digital-liability-floor-applies" = some .yes ∧
    answer minimumPast "two-year-digital-liability-floor-applies" = some .no ∧
    answer riskIsNotAblieferung "two-year-digital-liability-floor-applies" = some .unknown ∧
    answer actualDeliveryMissing "digital-elements-defective-during-provision" = some .unknown := by decide

theorem longer_duration_and_actual_digital_conformity_each_matter :
    answer maintained "digital-elements-conform-during-provision" = some .yes ∧
    answer longerAgreement "two-year-digital-liability-floor-applies" = some .no ∧
    answer longerAgreement "digital-elements-defective-during-provision" = some .yes ∧
    answer unavailableFloorDuringLongerAgreedDuration "digital-elements-defective-during-provision" = some .yes ∧
    answer independentHardwareFailure "goods-defective-at-risk" = some .yes ∧
    answer independentHardwareFailure "digital-elements-conform-during-provision" = some .yes ∧
    answer snapshotWrongUnit "digital-elements-defective-during-provision" = some .unknown ∧
    answer snapshotExtentDisputed "digital-elements-defective-during-provision" = some .disputed ∧
    answer snapshotDisputed "digital-elements-defective-during-provision" = some .disputed := by decide

private def demo (code description : String) (f : Facts) : PackageCase := {
  id := "WARE-D-" ++ code, description, findings := f.rules, asOf := some f.context.now,
  issues := ["Vertragszuordnung, Gefahrübergang, Ablieferung und Bewertung sind getrennt. Erwartbare Zeiträume, kalendarisches Mindestende und weitere Wirksamkeitsfragen sind rechtlich bestimmte Fallbefunde."] }

def cases : List PackageCase := [
  demo "CARRIER" "Kauf einer körperlichen Archiv-DVD, die ausschließlich die digitalen Inhalte trägt. Eigene gesetzliche Regeln für die Rechte bei Mängeln." soleCarrier,
  demo "CARRIER-OTHER-FUNCTION" "Der verkaufte Datenträger verfügt über eigenständige Funktionen jenseits der bloßen digitalen Inhaltsübermittlung." otherCarrierFunction,
  demo "SEPARABLE-DIGITAL-PART" "Router kann seine Funktionen ohne die separat zu prüfende, im selben Kauf verbundene Digitalleistung erfüllen. Geprüft wird der digitale Teil." digitalChunk,
  demo "SEPARABLE-HARDWARE-PART" "Derselbe Kauf umfasst beide Teile. Hier wird die Hardware des Routers geprüft." sameHardware,
  demo "SEPARATE-CONTRACT" "Der digitale Zusatz gehört zu einem anderen Vertrag als die körperliche Sache." unrelatedChunk,
  demo "NECESSITY-OPEN" "Ob die Funktionen der Ware ohne das bezeichnete digitale Produkt erfüllt werden können, bleibt offen." doubtfulFunction,
  demo "OTHER-THING" "Die benannte Verbindung betrifft eine andere Sache als die des geprüften Kaufvertrags." differentThing,
  demo "ESSENTIAL-THIRD-PARTY" "Der Verkäufer schuldet die funktional erforderliche tatsächliche Bereitstellung des digitalen Elements durch einen Dritten. Alle anfänglichen Anforderungen sind belegt." basic,
  demo "ESSENTIAL-BY-SELLER" "Der Verkäufer hat eigene Bereitstellung der erforderlichen Digitalleistung übernommen." explicitSelf,
  demo "ESSENTIAL-DOUBT" "Der genaue Umfang der Verkäuferpflicht für das vom Kauf erfasste Funktionselement ist rechtlich zweifelhaft." doubt,
  demo "ESSENTIAL-NO-UNDERTAKING" "Bereitstellung durch den Verkäufer ist für den konkreten Kauf ausdrücklich ausgeschlossen." actualNoDuty,
  demo "ESSENTIAL-UNDERTAKING-OPEN" "Zu einer übernommenen Bereitstellungspflicht fehlen rechtlich verwertbare Befunde. Die Fallakte bestätigt keinen qualifizierten rechtlichen Zweifel." unknownDuty,
  demo "PURCHASE-PRE-2022" "Der Kauf am 31. Dezember 2021 liegt vor der Anwendbarkeit der aktuellen Sondervorschriften." before2022,
  demo "PURCHASE-PRE-REPAIR-REFORM" "Kauf am 30. Juli 2026 mit älterem Normenstand nach Art. 229 § 72 EGBGB." beforeRepairAct,
  demo "PURCHASE-REPAIR-REFORM-BOUNDARY" "Kauf am 31. Juli 2026. Nur der Anwendungsbereich der aktuellen Fassung wird hier geprüft." currentBoundary,
  demo "INITIAL-SUBJECTIVE-DEFECT" "Die im Vertrag zugesagte Netzfunktion fehlt beim Gefahrübergang." deficientSubjective,
  demo "INITIAL-OBJECTIVE-DEFECT" "Die zum Gefahrübergang einschlägige gewöhnlich zu erwartende Gerätesicherheit fehlt." deficientObjective,
  demo "INITIAL-MOUNTING-DEFECT" "Verkäufer montiert die Ware unsachgemäß. Einschlägige digitale Installation an sich entspricht den Vorgaben." defectiveMounting,
  demo "INITIAL-WRONG-TIME" "Zur digitalen Installation liegt nur ein Befund zu einem anderen Zeitpunkt als dem festgestellten Gefahrübergang vor." wrongRisk,
  demo "INSTALLATION-REQUIRED-OPEN" "Installation ist erforderlich. Ob sie durchgeführt wurde und sachgemäß war, bleibt offen." notInstalledYet,
  demo "INSTALLATION-NOT-REQUIRED" "Für dieses digitale Element ist eine Installation ausdrücklich nicht erforderlich." installationNotNeeded,
  demo "INSTALLATION-FAULT-NEUTRAL" "Unsachgemäße Installation weder mit Ursache beim Unternehmer noch in einem Mangel einer einschlägigen Anleitung." independentInstallation,
  demo "INSTALLATION-SELLER-FAULT" "Unsachgemäße Installation geht kausal auf den Verkäufer zurück. Eine fehlerhafte Anleitung ist nicht beteiligt." sellerCausedInstallation,
  demo "INSTALLATION-PROVIDER-INSTRUCTION" "Die übergebene mangelhafte Anleitung des tatsächlichen Bereitstellers verursacht die unsachgemäße Installation." providerCause,
  demo "INSTALLATION-UNRELATED-INSTRUCTION" "Verbraucherin wählt selbst eine fehlerhafte Anleitung eines unbeteiligten Dritten." unrelatedInstruction,
  demo "INSTALLATION-PROVIDER-IDENTITY-OPEN" "Unklar bleibt, ob die fehlerhafte Anleitung vom tatsächlichen Bereitsteller stammt." supplierIdentityOpen,
  demo "UPDATE-AGREED-OMITTED" "Nach Gefahrübergang bleibt ein vertraglich vereinbartes fälliges Upgrade aus." missedUpgrade,
  demo "UPDATE-AGREED-DELIVERED" "Das vereinbarte Upgrade wurde innerhalb der rechtlich bestimmten Zeit mit rechtlich ausreichendem Inhalt bereitgestellt." agreedUpgradeDelivered,
  demo "UPDATE-AGREED-LATE" "Das Upgrade wurde tatsächlich erst nach Ablauf der rechtlich bestimmten Frist geliefert." tooLateUpgrade,
  demo "UPDATE-AGREED-DEFECTIVE" "Software ist an sich rechtzeitig verfügbar. Die übermittelte Aktualisierung erfüllt die konkrete Vertragspflicht inhaltlich nicht." defectiveUpgrade,
  demo "UPDATE-NECESSARY-COMPLIES" "Rechtlich notwendiges Sicherheitsupdate wurde rechtzeitig bereitgestellt. Die Verbraucherin wurde rechtzeitig informiert." securityComplies,
  demo "UPDATE-NOT-ANNOUNCED" "Notwendiges Update wurde zur Verfügung gestellt, die Unterrichtung der Verbraucherin blieb aus." unnotifiedUpdate,
  demo "UPDATE-FUNCTION-EXTENSION-ONLY" "Die vorgeschlagene Funktionserweiterung dient nicht der Erhaltung der Vertragsmäßigkeit. Eine vertragliche Updatepflicht fehlt in der geprüften Akte." irrelevantUpgrade,
  demo "UPDATE-NOTICE-OPEN" "Rechtzeitige Bereitstellung ist belegt. Ob die Verbraucherin rechtzeitig unterrichtet wurde, bleibt offen." uncertainInformation,
  demo "UPDATE-DURATION-OPEN" "Es fehlt der Befund zur Berücksichtigung von Umständen und Vertragsart bei der erwartbaren Dauer." uncertainExpectedPeriod,
  demo "UPDATE-FOREIGN-DUPLICATES" "Einträge eines anderen Gegenstands betreffen weder das erfasste Update noch den Aktualisierungszeitraum dieser Ware." foreignDuplicates,
  demo "UPDATE-LOCAL-DUPLICATES" "Für dasselbe Update desselben Elements und denselben Pflichtgrund liegen abzugleichende Angaben vor." localDuplicates,
  demo "UPDATE-OUTSIDE-SALES-DUTY" "Der Verkäufer schuldet die Bereitstellung im geprüften Kauf ausdrücklich nicht. Die Updateakte enthält Angaben zum Zeitraum, die keine kaufspezifische Pflicht ergeben." excludedUpdateScope,
  demo "UPDATE-SPECIFIC-VALID-DEVIATION" "Konkrete objektive Abweichung wurde der Verbraucherin vor ihrer Erklärung eigens mitgeteilt sowie ausdrücklich und gesondert vereinbart." waivedUpdate,
  demo "UPDATE-WRONG-DEVIATION-FEATURE" "Die formell passende Abrede bezieht sich auf ein anderes Merkmal." wrongDeviation,
  demo "UPDATE-DEVIATION-LATE-ADVICE" "Der besondere Hinweis erfolgte zum gleichen festgestellten Zeitpunkt wie die Vertragserklärung. Für die Abweichung wäre er vorher erforderlich gewesen." lateDeviation,
  demo "UPDATE-DEVIATION-NO-SEPARATE-ACCEPTANCE" "Die Abweichung wurde ausdrücklich, aber nicht gesondert vereinbart." inseparateDeviation,
  demo "INSTALL-NO-LIABILITY" "Ein notwendiges bereitgestelltes und gesetzeskonform angekündigtes Update wurde innerhalb der angemessenen Frist nicht installiert. Genau diese Unterlassung verursacht den bezeichneten späteren Mangel allein." liabilityException,
  demo "INSTALL-NO-WARNING" "Unterrichtung über das Update ist belegt, ein Hinweis auf die Folgen unterlassener Installation fehlt ausdrücklich." liabilityNoWarning,
  demo "INSTALL-WARNING-NOT-ATTRIBUTABLE" "Die konkrete Warnung war dem Verkäufer nicht als gesetzlich geschuldete Unterrichtung zuzurechnen." liabilityWarningNotAttributed,
  demo "INSTALL-NO-ACTUAL-UPDATE" "Warnung und Angemessenheit der Installation sind erfasst. Das Update wurde tatsächlich nicht bereitgestellt." liabilityNoSupply,
  demo "INSTALL-NOT-SOLE-CAUSE" "Ein zusätzlicher eigener Fehler verursacht dieselbe Beeinträchtigung. Updateversäumnis ist nicht allein ursächlich." liabilityNotSole,
  demo "INSTALL-BAD-INSTRUCTIONS" "Die nicht ordnungsgemäße Installation geht auf die mangelhafte Installationsanleitung zurück, die der Verbraucherin bereitgestellt wurde." liabilityBadInstructions,
  demo "INSTALL-PERIOD-RUNNING" "Die rechtlich angemessene Installationsfrist endet erst nach dem untersuchten Bewertungszeitpunkt des Mangels." liabilityStillTime,
  demo "INSTALL-IN-TIME" "Das Update wurde vom Verbraucher innerhalb der angemessenen Frist sachgemäß installiert." liabilityAlreadyInstalled,
  demo "INSTALL-EXCUSE-AND-HARDWARE-DEFECT" "Die besondere Haftungsausnahme für den Update-Mangel und der eigene Montagefehler bei Gefahrübergang werden getrennt geprüft." liabilityExcuseNoOtherDefectHealed,
  demo "ONGOING-DIGITAL-CONFORM" "Nach Gefahrübergang bleiben die digitalen Elemente im kürzeren vereinbarten Zeitraum am geprüften Werktag vertragsgemäß." maintained,
  demo "ONGOING-MINIMUM-EXTENDS" "Geprüfter digitaler Mangel nach dem kürzeren vereinbarten Zeitraum, aber innerhalb der zweijährigen Mindestdauer ab Ablieferung der Ware." minimumExtends,
  demo "ONGOING-MINIMUM-LAST" "Der geprüfte digitale Mangel tritt an der letzten rechtlich erfassten Zeitmarke vor Ende der Mindestdauer auf." minimumLast,
  demo "ONGOING-MINIMUM-END" "Der ausgewertete Zustand liegt an der ersten nicht mehr erfassten Zeitmarke. Vertraglicher Zeitraum war schon vorher abgelaufen." minimumPast,
  demo "ONGOING-RISK-NOT-DELIVERY" "Vorgelegter Mindestdauerbeleg setzt irrtümlich am früheren Gefahrübergang statt an der Ablieferung an." riskIsNotAblieferung,
  demo "ONGOING-ACTUAL-DELIVERY-OPEN" "Tatsächliche Ablieferung als rechtlicher Fristanker ist offen. Der kürzere vereinbarte Zeitraum ist im Prüfzeitpunkt schon abgelaufen." actualDeliveryMissing,
  demo "ONGOING-LONGER-AGREEMENT" "Mangel an den digitalen Elementen im längeren vereinbarten Bereitstellungszeitraum nach Ablauf der zweijährigen Mindestdauer." longerAgreement,
  demo "ONGOING-LONGER-AGREEMENT-CONFORM" "Digitaler Leistungszustand im längeren vereinbarten Bereitstellungszeitraum ist belegt vertragsgemäß." longerAgreementConforms,
  demo "ONGOING-HARDWARE-OTHER-ISSUE" "Die spätere digitale Leistung ist vertragsgemäß. Beim ursprünglichen Gefahrübergang fehlt unabhängig davon eine Montageanforderung der Kaufsache." independentHardwareFailure,
  demo "ONGOING-SNAPSHOT-WRONG-ELEMENT" "Der spätere technische Befund betrifft ein anderes digitales Element." snapshotWrongUnit,
  demo "ONGOING-SNAPSHOT-DISPUTED" "Zur identischen späteren digitalen Anforderung liegen je ein positiver und ein negativer konkreter Befund vor." snapshotDisputed,
  demo "ONGOING-SNAPSHOT-EXTENT-DISPUTED" "Die Zustandsprobe betrifft dasselbe Element und dieselbe Zeit. Ihre Repräsentativität für diese Anforderung ist ausdrücklich streitig." snapshotExtentDisputed,
  demo "ONGOING-NO-AGREED-DURATION" "Dauerbereitstellung ist vereinbart, ihre Länge wurde ausdrücklich nicht bestimmt. Objektiv erwartbare Dauer ist rechtlich ermittelt." withoutAgreedPeriod,
  demo "ONGOING-AGREEMENT-DURATION-UNKNOWN" "Die Dauerbereitstellung steht fest. Ob die Parteien ihre Dauer geregelt haben, bleibt offen." agreementDurationUnknown,
  demo "ONGOING-EXPECTED-DURATION-UNKNOWN" "Parteien legten keine Länge fest. Objektiv zu erwartende Länge ist nicht ermittelt." expectedDurationUnknown,
  demo "ONGOING-MINIMUM-UNKNOWN-LONGER-TERM" "Die lange vertragliche Dauer reicht über den Beurteilungstag. Der Beleg zur Mindestdauer fehlt." unavailableFloorDuringLongerAgreedDuration,
  demo "ONGOING-ONLY-SINGLE-PROVISION" "Vereinbart ist nur eine einzelne digitale Leistung oder Reihe einzelner Bereitstellungen." simpleDigitalSupplyNotLongTerm]

end Examples

def package : Package :=
  ⟨"consumer-goods-digital-elements", "Verbrauchsgüterkauf, digitale Bestandteile und digitale Elemente nach §§ 475a–475c BGB", Examples.cases⟩

end GermanLegalLean.BGB.ConsumerGoodsDigitalElements
