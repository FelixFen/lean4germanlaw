import GermanLegalLean.Statutes.BGB.LandRegisterTransactions
import GermanLegalLean.Statutes.BGB.OwnershipProtectionAndCoownership

namespace GermanLegalLean.BGB.RealCharges

open PerformanceBreach (Occurrence Record)

abbrev recurringSource := "bgb.1105.1.1.recurring-performance"
abbrev adaptationSource := "bgb.1105.1.2.determinable-automatic-adjustment"
abbrev appurtenantSource := "bgb.1105.2.1.benefits-current-owner-of-other-parcel"
abbrev shareSource := "bgb.1106.1.only-registered-coowner-share"
abbrev interestReferenceSource := "bgb.1107.1.corresponding-mortgage-interest-rules"
abbrev interestEffectsOpenSource := "bgb.1107.1.other-single-performance-effects-open"
abbrev personalLiabilitySource := "bgb.1108.1.1.owner-personally-liable-for-due-performances"
abbrev personalExceptionSource := "bgb.1108.1.1.otherwise-determined"
abbrev severalDebtorsSource := "bgb.1108.2.1.divided-servient-owners-jointly-liable"
abbrev benefitContinuesSource := "bgb.1109.1.1.continues-for-benefited-parts"
abbrev proportionalSource := "bgb.1109.1.2.divisible-proportional-to-size"
abbrev indivisibleSource := "bgb.1109.1.2.indivisible-under-section-432"
abbrev noAggravationSource := "bgb.1109.1.3.no-more-burden-in-doubt"
abbrev selectionSource := "bgb.1109.2.1.selected-part-alone"
abbrev selectionReceiverSource := "bgb.1109.2.2.declaration-to-land-registry"
abbrev selectionEntrySource := "bgb.1109.2.2.entry-required"
abbrev selectionThirdRightsSource := "bgb.1109.2.2.third-rights-and-later-restrictions"
abbrev retainedSource := "bgb.1109.2.3.retained-part-after-sale"
abbrev soleBenefitSource := "bgb.1109.3.1.one-benefited-part-alone"
abbrev inseparableSource := "bgb.1110.1.appurtenant-charge-inseparable"
abbrev cannotLinkSource := "bgb.1111.1.1.personal-charge-cannot-be-appurtenant"
abbrev assignmentBarSource := "bgb.1111.2.1.nonassignable-performance-bars-disposal"
abbrev exclusionSource := "bgb.1112.1.corresponding-holder-exclusion"

private def branch (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨"real-charge-" ++ id, sources, subject, outcome, guard, if guard.established then time else none⟩

private def observed (event : Occurrence) (atReview : Tick) (label : String) (sources : List String) : Guard :=
  .all [.check (label ++ " ist durch eine Ereigniskennung bestimmt") !event.name.isEmpty,
    event.observed atReview label sources]

private def sameEvent (a b : Occurrence) : Bool := a.name == b.name && a.atTime == b.atTime

private def noLaterThan (earlier later : Occurrence) (label source : String) : Guard :=
  if earlier.atTime == later.atTime && !sameEvent earlier later then .fact label .unknown [source]
  else .check label (earlier.atTime ≤ later.atTime)

private def knownTime (value : Option Tick) (label : String) (source : String) (test : Tick → Guard) : Guard :=
  match value with | some t => test t | none => .fact label .unknown [source]

private def completedProof : Evidence → Evidence
  | .no => .unknown
  | e => e

inductive Beneficiaries where
  | specificPerson (person : String)
  | currentOwnerOf (dominant : Possession.Thing) (ownerAtFoundation : String) (ownerEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def Beneficiaries.foundingHolder : Beneficiaries → Option String
  | .specificPerson person => some person
  | .currentOwnerOf _ owner _ => some owner
  | _ => none

def Beneficiaries.personal : Beneficiaries → Evidence
  | .specificPerson _ => .yes | .currentOwnerOf .. => .no | .unknown => .unknown | .disputed => .disputed

def Beneficiaries.boundParcel (b : Beneficiaries) (plot : Possession.Thing) (source : String) : Guard :=
  match b with
  | .currentOwnerOf dominant owner _ => .all [dominant.identified, dominant.isKind .land source,
    .check "Begünstigtes Grundstück ist bestimmt und vom belasteten Grundstück verschieden"
      (!owner.isEmpty && dominant.id != plot.id)]
  | .specificPerson _ => .bottom
  | .unknown => .fact "Begünstigung ist an das jeweilige Eigentum eines anderen Grundstücks geknüpft" .unknown [source]
  | .disputed => .fact "Begünstigung ist an das jeweilige Eigentum eines anderen Grundstücks geknüpft" .disputed [source]

def Beneficiaries.foundingScope (b : Beneficiaries) (plot : Possession.Thing) (source : String) : Guard :=
  match b with
  | .specificPerson person => .check "Bei der Bestellung ist die begünstigte Person bestimmt" !person.isEmpty
  | .currentOwnerOf _ _ title => .all [b.boundParcel plot source,
    .fact "Begünstigte Person bei Bestellung ist der damalige Eigentümer des anderen Grundstücks" title [source]]
  | .unknown => .fact "Bestellte Begünstigung und beteiligte Rechtsperson sind bestimmt" .unknown [source]
  | .disputed => .fact "Bestellte Begünstigung und beteiligte Rechtsperson sind bestimmt" .disputed [source]

inductive LandExtent where
  | entireParcel
  | coownerShare (share : String) (ownership : OwnershipProtectionAndCoownership.FractionalOwnership)
  | bareFraction (label : String)
  | unknown | disputed
  deriving Repr

def LandExtent.key : LandExtent → String
  | .entireParcel => "gesamtes Grundstück"
  | .coownerShare id _ | .bareFraction id => id
  | .unknown => "ungeklärter Belastungsumfang"
  | .disputed => "streitiger Belastungsumfang"

def LandExtent.acceptable (f : LandExtent) (plot : Possession.Thing) (owner : String) (atTime : Tick) : Guard :=
  let source := shareSource
  match f with
  | .entireParcel => .top
  | .coownerShare key owners => .all [
      .check "Miteigentumsakte betrifft dieses Grundstück und den Bestellungszeitpunkt"
        (plot.id == owners.thing.id && owners.asOf == atTime),
      owners.scope, owners.shareGuard owner key source]
  | .bareFraction _ => .check "Bezeichneter Bruchteil ist einem Miteigentumsanteil zugeordnet" false
  | .unknown => .fact "Reallast betrifft ein ganzes Grundstück oder einen konkret zugeordneten Miteigentumsanteil" .unknown [source]
  | .disputed => .fact "Reallast betrifft ein ganzes Grundstück oder einen konkret zugeordneten Miteigentumsanteil" .disputed [source]

structure Terms where
  obligation : String
  repeatedPerformance : Evidence := .unknown
  payableOutOfThisLand : Evidence := .unknown
  deriving Repr

def Terms.scope (t : Terms) : Guard := .all [
  .check "Geschuldete Leistung ist konkret bezeichnet" !t.obligation.isEmpty,
  .fact "Leistung ist ihrem festgestellten Inhalt nach wiederkehrend" t.repeatedPerformance [recurringSource],
  .fact "Leistung ist aus dem konkret belasteten Grundstück zu entrichten" t.payableOutOfThisLand [recurringSource]]

inductive Foundation where
  | assessed (valid : Evidence)
  | registered (f : LandRegisterTransactions.AgreementFacts) (validContent matchingExtent : Evidence)
  | unknown | disputed
  deriving Repr

structure EndOfCharge where
  occurred : Occurrence
  right : String
  parcel : String
  extinguishesThisCharge : Evidence := .unknown
  deriving Repr

structure Charge where
  id : String
  plot : Possession.Thing
  foundingOwner : String
  scopeOfLand : LandExtent
  beneficiaries : Beneficiaries
  terms : Terms
  entered : Occurrence
  asOf : Tick
  foundation : Foundation
  ends : Record EndOfCharge := {}
  deriving Repr

def Charge.identity (c : Charge) (source : String) : Guard := .all [
  c.plot.identified, c.plot.isKind .land source,
  .check "Reallast und konkret bestellende Person sind bezeichnet" (!c.id.isEmpty && !c.foundingOwner.isEmpty)]

def Charge.content (c : Charge) (source : String) : Guard := .all [
  c.identity source, c.terms.scope, c.beneficiaries.foundingScope c.plot source,
  c.scopeOfLand.acceptable c.plot c.foundingOwner c.entered.atTime]

def Charge.foundationGuard (c : Charge) (source : String) : Guard :=
  match c.foundation with
  | .assessed e => .fact "Wirksame dingliche Bestellung der Reallast im bezeichneten Umfang ist belegt" e [source]
  | .registered f validity scope => .all [(LandRegisterTransactions.concurrenceRule f).guard,
    .check "Belastung, Gegenstand und seinerzeit bestellender Eigentümer betreffen denselben Grundbuchvorgang"
      (f.operation == .burdenLand c.id && f.matter.parcel == c.plot.id && f.matter.holder == c.foundingOwner &&
        some f.matter.other == c.beneficiaries.foundingHolder && f.matter.asOf == c.asOf),
    .fact "Konkret bestellter dinglicher Inhalt ist die bezeichnete Reallast" validity [source],
    .fact "Einigung und Eintragung erfassen genau den gesamten Grundstücks- oder den bezeichneten Miteigentumsumfang"
      scope [source],
    match f.agreement.selected, f.registration.selected with
    | some a, some entry =>
        let date := if a.observation.atTime ≤ entry.observation.atTime then entry.observation else a.observation
        .check "Grundbuchvollzug ist das genau bezeichnete Bestellungsereignis" (sameEvent date c.entered)
    | _, _ => .fact "Zeitlich zugeordneter Vollzug der Reallastbestellung" .unknown [source]]
  | .unknown => .fact "Wirksame dingliche Bestellung der Reallast" .unknown [source]
  | .disputed => .fact "Wirksame dingliche Bestellung der Reallast" .disputed [source]

def Charge.constitutedAt (c : Charge) (time : Tick) (source : String) : Guard := .all [
  c.content source, .check "Prüfzeit liegt spätestens beim Bewertungszeitpunkt" (time ≤ c.asOf),
  observed c.entered time "Dingliche Bestellung der bezeichneten Reallast" [source], c.foundationGuard source]

private def EndOfCharge.matches (e : EndOfCharge) (c : Charge) (time : Tick) (source : String) : Guard := .all [
    .check "Beendigung betrifft genau diese Reallast am bezeichneten Grundstück"
      (e.right == c.id && e.parcel == c.plot.id),
    observed e.occurred time "Rechtlich relevantes Ende der Reallast" [source],
    if c.entered.atTime < e.occurred.atTime then .top
    else .fact "Rechtliche Reihenfolge von Bestellung und Beendigung" .unknown [source],
    .fact "Der bezeichnete Vorgang lässt das konkret geprüfte Recht erlöschen" e.extinguishesThisCharge [source]]

def Charge.activeAt (c : Charge) (time : Tick) (source : String) : Guard := .all [
  c.constitutedAt time source,
  .deny (c.ends.guard "Eigenständiges Erlöschen dieser Reallast" [source] (fun e => e.matches c time source))]

def Charge.beforeEvent (c : Charge) (occasion : Occurrence) (source : String) : Guard := .all [
  c.constitutedAt occasion.atTime source,
  .deny (c.ends.guard "Eigenständiges Erlöschen dieser Reallast vor dem geprüften Ereignis" [source] fun e => .all [
    e.matches c occasion.atTime source,
    if e.occurred.atTime == occasion.atTime then
      if sameEvent e.occurred occasion then .bottom
      else .fact "Das eigenständige Erlöschen liegt rechtlich vor dem gleich datierten Ereignis" .unknown [source]
    else .check "Eigenständiges Erlöschen geht dem geprüften Ereignis voraus" (e.occurred.atTime < occasion.atTime)])]

def chargeContentRule (c : Charge) : Branch String :=
  branch "recurring-real-charge-content" [recurringSource] c.id
    "Die bezeichnete wiederkehrende Leistung aus dem Grundstück kann Inhalt einer Reallast sein."
    (c.content recurringSource)

def chargeCreatedRule (c : Charge) : Branch String :=
  branch "real-charge-registered" [recurringSource] c.id
    "Die konkret bezeichnete Reallast ist für den ausgewiesenen Grundstücksumfang wirksam bestellt."
    (c.constitutedAt c.asOf recurringSource) (some c.entered.atTime)

structure Adjustment where
  charge : Charge
  agreementItem : String
  inThisAgreement : Evidence := .unknown
  providesAutomaticChange : Evidence := .unknown
  kindDeterminedFromTerms : Evidence := .unknown
  extentDeterminedFromTerms : Evidence := .unknown
  deriving Repr

def automaticAdjustmentRule (a : Adjustment) : Branch String :=
  let source := adaptationSource
  branch "automatic-adjustment-permissible" [source] a.charge.id
    "Die bezeichnete Bestimmung über die eigenständige Anpassung kann Inhalt der Reallast sein."
    (.all [a.charge.content source, .check "Anpassungsklausel ist konkret bezeichnet" !a.agreementItem.isEmpty,
      .fact "Klausel gehört zur geprüften Vereinbarung über genau diese Reallast" a.inThisAgreement [source],
      .fact "Leistungen sollen sich ohne weiteres an veränderte Verhältnisse anpassen" a.providesAutomaticChange [source],
      .fact "Art der Belastung lässt sich aus den vereinbarten Voraussetzungen bestimmen" a.kindDeterminedFromTerms [source],
      .fact "Umfang der Belastung lässt sich aus den vereinbarten Voraussetzungen bestimmen" a.extentDeterminedFromTerms [source]])

def appurtenantChargeRule (c : Charge) : Branch String :=
  branch "established-for-current-owner-of-other-parcel" [appurtenantSource] c.id
    "Die Reallast ist zugunsten des jeweiligen Eigentümers des konkret bezeichneten anderen Grundstücks bestellt."
    (.all [c.constitutedAt c.asOf appurtenantSource, c.beneficiaries.boundParcel c.plot appurtenantSource])
    (some c.entered.atTime)

def coownerShareRule (c : Charge) : Branch String :=
  branch "only-coowner-share-may-be-burdened" [shareSource] c.id
    "Der konkret bezeichnete Bruchteil ist der Anteil eines Miteigentümers und darf mit der Reallast belastet werden."
    (.all [c.identity shareSource, match c.scopeOfLand with
      | .entireParcel => .bottom
      | _ => c.scopeOfLand.acceptable c.plot c.foundingOwner c.entered.atTime])

structure Installment where
  charge : Charge
  id : String
  derivedFromTerms : Evidence := .unknown
  due : Occurrence
  dueLegallyFixed : Evidence := .unknown
  beneficiary : String
  rightToInstallment : Evidence := .unknown
  otherPersonalLiabilityDetermined : Evidence := .unknown
  deriving Repr

def Installment.scope (p : Installment) (source : String) : Guard := .all [
  p.charge.constitutedAt p.charge.asOf source,
  .check "Einzelleistung und der konkret Berechtigte sind identifiziert" (!p.id.isEmpty && !p.beneficiary.isEmpty),
  .fact "Die bezeichnete Einzelleistung folgt aus den Bedingungen genau dieser Reallast" p.derivedFromTerms [source],
  .fact "Der bezeichneten Person steht genau diese Einzelleistung zu" p.rightToInstallment [source]]

def Installment.maturity (p : Installment) (time : Tick) (source : String) : Guard := .all [
  p.scope source, p.charge.activeAt p.due.atTime source,
  observed p.due time "Maßgeblicher Eintritt der Fälligkeit dieser Einzelleistung" [source],
  .fact "Fälligkeit für diese Einzelleistung ist rechtlich bestimmt" p.dueLegallyFixed [source]]

structure Arrears where
  performance : Installment
  unpaidAtReview : Evidence := .unknown
  deriving Repr

def Arrears.scope (f : Arrears) : Guard :=
  let source := interestReferenceSource
  .all [f.performance.maturity f.performance.charge.asOf source,
    .fact "Die fällig gewordene einzelne Leistung steht im geprüften Umfang noch aus" f.unpaidAtReview [source]]

def interestReferenceRule (p : Installment) : Branch String :=
  branch "interest-analogy-for-individual-performance" [interestReferenceSource] p.id
    "Für die konkret bezeichnete Einzelleistung gelten Vorschriften für die Zinsen einer Hypothekenforderung entsprechend."
    (p.scope interestReferenceSource)

def arrearsTransferRule (f : Arrears) (goodFaithExcluded : Bool) : Branch String :=
  let source := interestReferenceSource
  branch (if goodFaithExcluded then "arrears-excluded-from-public-faith" else "arrears-follow-assignment-rules")
    [source] f.performance.id
    (if goodFaithExcluded then "Auf die konkret rückständige Einzelleistung findet § 892 entsprechend § 1159 Abs. 2 keine Anwendung."
    else "Für die Übertragung der rückständigen Einzelleistung und das Verhältnis zum neuen Gläubiger gelten nach § 1159 Abs. 1 die allgemeinen Regeln der Forderungsübertragung.")
    f.scope

structure OwnershipEnd where
  act : Occurrence
  owner : String
  parcel : String
  endsThisOwnership : Evidence := .unknown
  deriving Repr

structure OwnerPeriod where
  owner : String
  parcel : String
  burdenedExtent : String
  started : Occurrence
  titleInLaw : Evidence := .unknown
  ends : Record OwnershipEnd := {}
  deriving Repr

def OwnerPeriod.holdsAt (f : OwnerPeriod) (instant : Occurrence) (review : Tick) (source : String) : Guard :=
  let ended := f.ends.guard "Ende des Eigentums im geprüften Zeitraum" [source] fun e => .all [
    observed e.act instant.atTime "Beendigung des bezeichneten Eigentums" [source],
    .check "Beendigung betrifft dieselbe Person und dasselbe Grundstück" (e.owner == f.owner && e.parcel == f.parcel),
    (if e.act.atTime < f.started.atTime then
      .fact "Rechtliche Reihenfolge des Eigentumserwerbs und des bezeichneten Endes ist geklärt" .unknown [source]
     else .top),
    if e.act.atTime == instant.atTime && !sameEvent e.act instant then
      .fact "Ende des Eigentums liegt beim Eintritt der Fälligkeit bereits vor" .unknown [source]
    else .top,
    .fact "Bezeichneter Vorgang beendet dieses Eigentum" e.endsThisOwnership [source]]
  .all [.check "Eigentümer, Gegenstand und Umfang des dinglichen Eigentums sind konkret bezeichnet"
      (!f.owner.isEmpty && !f.parcel.isEmpty && !f.burdenedExtent.isEmpty && instant.atTime ≤ review),
    observed f.started instant.atTime "Begründung des Eigentums der konkret bezeichneten Person" [source],
    if f.started.atTime == instant.atTime && !sameEvent f.started instant then
      .fact "Eigentum ist beim Eintritt der Fälligkeit rechtlich bereits erworben" .unknown [source]
    else .top,
    .fact "Eigentum im konkret abgegrenzten Zeitraum und Umfang ist rechtlich festgestellt" f.titleInLaw [source],
    .deny ended]

def OwnerPeriod.ofChargedPropertyAt (f : OwnerPeriod) (p : Installment) (source : String) : Guard := .all [
  f.holdsAt p.due p.charge.asOf source,
  .check "Eigentum betrifft genau das belastete Grundstück und den belasteten Umfang"
    (f.parcel == p.charge.plot.id && f.burdenedExtent == p.charge.scopeOfLand.key)]

def personalLiabilityRule (p : Installment) (f : OwnerPeriod) (exception : Bool) : Branch String :=
  let source := if exception then personalExceptionSource else personalLiabilitySource
  let other := Guard.fact "Für diesen Umfang der persönlichen Haftung ist wirksam etwas anderes bestimmt"
    p.otherPersonalLiabilityDetermined [source]
  branch (if exception then "personal-liability-varied" else "owner-at-maturity-personally-liable") [source] p.id
    (if exception then "Eine andere Bestimmung verdrängt die gesetzliche persönliche Haftung für den bezeichneten Umfang."
    else s!"{f.owner} haftet für die konkret bezeichnete, während ihres oder seines Eigentums fällig gewordene Einzelleistung auch persönlich.")
    (.all [p.maturity p.charge.asOf source, f.ofChargedPropertyAt p source, if exception then other else .deny other])
    (some p.due.atTime)

structure ServientPartition where
  performance : Installment
  parcelDivided : String
  divided : Occurrence
  legallyEffectiveDivision : Evidence := .unknown
  continuesAgainstPart1 : Evidence := .unknown
  continuesAgainstPart2 : Evidence := .unknown
  first : OwnerPeriod
  second : OwnerPeriod
  deriving Repr

def jointLiabilityOnServientPartitionRule (f : ServientPartition) : Branch String :=
  let p := f.performance
  let source := severalDebtorsSource
  branch "owners-of-servient-parts-jointly-and-severally-liable" [source] p.id
    s!"{f.first.owner} und {f.second.owner} haften für diese Einzelleistung als Gesamtschuldner."
    (.all [p.maturity p.charge.asOf source,
      .check "Belastetes und geteiltes Grundstück sind identisch"
        (f.parcelDivided == p.charge.plot.id && f.first.parcel != f.parcelDivided && f.second.parcel != f.parcelDivided),
      observed f.divided p.due.atTime "Teilung des belasteten Grundstücks" [source],
      if f.divided.atTime == p.due.atTime && !sameEvent f.divided p.due then
        .fact "Die Teilung ist beim Fälligkeitseintritt rechtlich bereits vollzogen" .unknown [source]
      else .top,
      .check "Die bezeichneten Teilgrundstücke haben verschiedene Eigentümer im geprüften Zeitpunkt"
        (f.first.parcel != f.second.parcel && f.first.owner != f.second.owner),
      .fact "Grundstücksteilung ist für diese beiden Teilgrundstücke wirksam" f.legallyEffectiveDivision [source],
      f.first.holdsAt p.due p.charge.asOf source, f.second.holdsAt p.due p.charge.asOf source,
      .fact "Der erste Teil bleibt für diese Leistung dinglich belastet" f.continuesAgainstPart1 [source],
      .fact "Der zweite Teil bleibt für diese Leistung dinglich belastet" f.continuesAgainstPart2 [source],
      .deny (.fact "Für diesen Umfang der persönlichen Haftung ist wirksam etwas anderes bestimmt"
        p.otherPersonalLiabilityDetermined [personalExceptionSource])]) (some p.due.atTime)

structure KnowledgeWindow where
  learned : Occurrence
  endOfFollowingQuarter : Tick
  legallyThisCalendarWindow : Evidence := .unknown
  deriving Repr

structure AfterAssignment where
  performance : Installment
  previous : String
  transfer : Occurrence
  newCreditor : String
  claimantOnOwnerSide : String
  ownerIsInvolvedInThisTransfer : Evidence := .unknown
  claimTransferLegallyEffective : Evidence := .unknown
  knowledge : KnowledgeWindow
  deriving Repr

def afterAssignmentRule (f : AfterAssignment) : Branch String :=
  let p := f.performance
  let source := interestReferenceSource
  branch "near-term-reallast-installment-after-transfer" [source] p.id
    "Für die einzelne Leistung gelten im bezeichneten Zeitraum entsprechend § 1158 die §§ 406–408 und der Ausschluss des Gutglaubensschutzes gegenüber den dort bezeichneten Einwendungen."
    (.all [p.scope source, observed f.transfer p.charge.asOf "Übertragung der zugeordneten Rechtsposition" [source],
      observed f.knowledge.learned p.charge.asOf "Kenntnis des konkreten Eigentümers von der Übertragung" [source],
      .check "Bisheriger Gläubiger, neuer Gläubiger und Eigentümer sind dieser Einzelforderung zugeordnet"
        (!f.previous.isEmpty && f.newCreditor == p.beneficiary && f.previous != f.newCreditor && !f.claimantOnOwnerSide.isEmpty),
      .fact "Der genau bezeichnete Eigentümer betrifft dieses konkrete Rechtsverhältnis" f.ownerIsInvolvedInThisTransfer [source],
      .fact "Die konkrete Übertragung ist wirksam erfolgt" f.claimTransferLegallyEffective [source],
      .fact "Fälligkeitszeitpunkt der Einzelleistung ist rechtlich bestimmt" p.dueLegallyFixed [source],
      .fact "Maßgebliches Kalendervierteljahr und dessen Folgevierteljahr sind rechtlich bestimmt"
        f.knowledge.legallyThisCalendarWindow [source],
      .check "Kenntnis folgt der Übertragung und Fälligkeit liegt spätestens am Ende des Folgevierteljahrs"
        (f.transfer.atTime ≤ f.knowledge.learned.atTime && f.knowledge.learned.atTime ≤ f.knowledge.endOfFollowingQuarter &&
          p.due.atTime ≤ f.knowledge.endOfFollowingQuarter)])

def furtherInterestEffectsRule (p : Installment) : Branch String :=
  branch "further-mortgage-interest-analogies-open" [interestEffectsOpenSource] p.id
    "Weitere entsprechende Zinsregeln für diese Einzelleistung erfordern jeweils eine konkrete Zuordnung."
    (.all [p.scope interestEffectsOpenSource,
      .fact "Zuordnung des weitergehenden Hypotheken-, Verjährungs- und Vollstreckungstatbestands zur Einzelleistung"
        .unknown [interestEffectsOpenSource]])

structure IndividualSecurityAtEvent where
  installment : Installment
  owner : OwnerPeriod
  occasion : Occurrence
  arrearsAtEvent : Evidence := .unknown
  associatedSecurityExisted : Evidence := .unknown
  deriving Repr

def IndividualSecurityAtEvent.scope (f : IndividualSecurityAtEvent) : Guard :=
  let source := interestReferenceSource
  let p := f.installment
  .all [p.maturity f.occasion.atTime source,
    observed f.occasion p.charge.asOf "Rechtlich erheblicher Vorgang für die einzelne dingliche Haftung" [source],
    f.owner.holdsAt f.occasion p.charge.asOf source,
    .check "Das bezeichnete Eigentum betrifft dasselbe Grundstück und genau den belasteten Umfang"
      (f.owner.parcel == p.charge.plot.id && f.owner.burdenedExtent == p.charge.scopeOfLand.key),
    .fact "Leistung ist bei dem Vorgang rechtlich rückständig" f.arrearsAtEvent [source],
    .fact "Dingliche Haftung für genau diese Einzelleistung bestand beim geprüften Vorgang"
      f.associatedSecurityExisted [source]]

structure ThirdInstallmentInterest where
  right : String
  person : String
  installment : String
  existsAtEvent : Evidence := .unknown
  deriving Repr

def ThirdInstallmentInterest.scope (r : ThirdInstallmentInterest) (f : IndividualSecurityAtEvent) : Guard := .all [
  .check "Drittrecht und Berechtigter sind bestimmt und der konkret geprüften Einzelleistung zugeordnet"
    (!r.right.isEmpty && !r.person.isEmpty && r.person != f.installment.beneficiary && r.installment == f.installment.id),
  .fact "Der dritten Person steht bei dem geprüften Vorgang ein Recht an diesem Einzelanspruch zu"
    r.existsAtEvent [interestReferenceSource]]

def securityMergesWithOwnershipRule (f : IndividualSecurityAtEvent) (mergerOccurred : Evidence)
    (thirdRights : Record ThirdInstallmentInterest) (preserved : Bool) : Branch String :=
  let p := f.installment
  let source := interestReferenceSource
  let third := thirdRights.guard "Drittrecht an der einzelnen Leistung" [source] (·.scope f)
  branch (if preserved then "existing-third-right-preserves-arrears-security" else "arrears-security-ends-on-merger")
    [source] p.id
    (if preserved then "Das konkret bestehende Drittrecht verhindert entsprechend § 1178 Abs. 1 Satz 2 das Erlöschen dieser einzelnen dinglichen Haftung."
     else "Entsprechend § 1178 Abs. 1 Satz 1 erlischt die dingliche Haftung für die bezeichnete rückständige Einzelleistung mit der Vereinigung in derselben Person.")
    (.all [f.scope,
      .check "Eigentum und dingliche Haftungsposition für diese Einzelleistung sind in derselben Person vereinigt"
        (f.owner.owner == p.beneficiary),
      .fact "Der bezeichnete Vorgang bewirkt die Vereinigung der beiden Rechtspositionen"
        mergerOccurred [source],
      if preserved then third else .deny third]) (some f.occasion.atTime)

structure ThirdWaiverConsent where
  declared : Occurrence
  thirdRight : String
  installment : String
  declarant : String
  recipient : String
  effectiveConsent : Evidence := .unknown
  deriving Repr

structure ReleaseOfIndividualSecurity where
  eventScope : IndividualSecurityAtEvent
  creditor : String
  recipient : String
  declarationEffective : Evidence := .unknown
  relevantThirdRight : Record ThirdInstallmentInterest := {}
  consent : Record ThirdWaiverConsent := {}
  deriving Repr

def waiverOfArrearsSecurityRule (f : ReleaseOfIndividualSecurity) : Branch String :=
  let state := f.eventScope
  let p := state.installment
  let source := interestReferenceSource
  let consentNeeded := f.relevantThirdRight.guard "Drittrecht am rückständigen Einzelanspruch"
    [source] (·.scope state)
  let consent := f.relevantThirdRight.guard "Zustimmungsberechtigter Inhaber des Drittrechts" [source] (fun right =>
    .all [right.scope state, f.consent.guard "Bis zum Verzicht wirksam erklärte Drittzustimmung" [source] (fun c =>
      .all [observed c.declared state.occasion.atTime "Zustimmung des dritten Berechtigten" [source],
        .check "Zustimmung gilt dem Verzicht für genau diesen Anspruch und ist dem Begünstigten erklärt"
          (c.thirdRight == right.right && c.installment == p.id && c.declarant == right.person && c.recipient == state.owner.owner),
        .fact "Zustimmung ist für diesen Verzicht rechtswirksam erklärt"
          c.effectiveConsent [source]])])
  branch "waiver-of-arrears-security" [source] p.id
    "Der bezeichnete Verzicht auf die dingliche Haftung für diese einzelne rückständige Leistung ist entsprechend § 1178 Abs. 2 wirksam."
    (.all [state.scope, .check "Der Gläubiger erklärt den konkret bezeichneten Verzicht gegenüber dem Eigentümer"
        (f.creditor == p.beneficiary && f.recipient == state.owner.owner),
      .fact "Verzichtserklärung über diese einzelne rückständige Haftungsposition ist rechtswirksam zugegangen"
        f.declarationEffective [source],
      .any [.deny consentNeeded, consent]]) (some state.occasion.atTime)

structure BenefitedPart where
  land : Possession.Thing
  sizeInCommonUnits : Nat
  legallyMeasured : Evidence := .unknown
  gainsSpecialBenefit : Evidence := .unknown
  deriving Repr

structure BenefitedPartition where
  charge : Charge
  originalBenefitedParcel : String
  originalHolder : String
  divided : Occurrence
  legallyEffective : Evidence := .unknown
  holderBeforeDivision : Evidence := .unknown
  parts : List BenefitedPart
  allPartsIdentified : Evidence := .unknown
  deriving Repr

def BenefitedPartition.scope (f : BenefitedPartition) : Guard :=
  let c := f.charge
  let keys := f.parts.map (·.land.id)
  .all [c.beforeEvent f.divided benefitContinuesSource, c.beneficiaries.boundParcel c.plot benefitContinuesSource,
    (match c.beneficiaries with
      | .currentOwnerOf dominant _ _ => .check "Teilung betrifft genau das begünstigte Grundstück und die maßgebliche bisherige Person"
          (f.originalBenefitedParcel == dominant.id && !f.originalHolder.isEmpty)
      | .specificPerson _ => .bottom
      | .unknown => .fact "Auftretendes Teilungsgrundstück ist das begünstigte Grundstück" .unknown [benefitContinuesSource]
      | .disputed => .fact "Auftretendes Teilungsgrundstück ist das begünstigte Grundstück" .disputed [benefitContinuesSource]),
    observed f.divided c.asOf "Rechtlich erhebliche Teilung des begünstigten Grundstücks" [benefitContinuesSource],
    .fact "Bezeichnete Person war unmittelbar vor der Teilung als bisheriger Eigentümer berechtigt"
      f.holderBeforeDivision [benefitContinuesSource],
    .fact "Teilung gerade des begünstigten Grundstücks ist rechtlich wirksam" f.legallyEffective [benefitContinuesSource],
    .check "Die bezeichneten Teilgrundstücke sind voneinander und vom belasteten sowie bisherigen begünstigten Grundstück verschieden"
      (keys.eraseDups.length == keys.length && keys.all
        (fun part => part != f.originalBenefitedParcel && part != c.plot.id)),
    if f.allPartsIdentified == .yes then .check "Vollständige Teilung erfasst mindestens zwei Teilgrundstücke" (keys.length ≥ 2)
    else .top,
    .all (f.parts.map fun p => .all [p.land.identified, p.land.isKind .land benefitContinuesSource])]

def BenefitedPartition.hasPart (f : BenefitedPartition) (part : String) : Guard := .all [
  .check "Das geprüfte Teilgrundstück ist konkret bezeichnet" !part.isEmpty,
  if f.parts.any (fun p => p.land.id == part) then .top else
    .fact "Bezeichnetes Teilgrundstück ist im zugeordneten vollständigen Teilungsbestand feststellbar"
      (absentEvidence f.allPartsIdentified) [benefitContinuesSource]]

def BenefitedPartition.uniqueBenefit (f : BenefitedPartition) (part : String) : Guard := .all [
  f.hasPart part,
  (match f.parts.find? (fun p => p.land.id == part) with
    | some p => .fact "Reallast gereicht diesem Teil zum Vorteil" p.gainsSpecialBenefit [soleBenefitSource]
    | none => .fact "Vorteil des bezeichneten Teils" (absentEvidence f.allPartsIdentified) [soleBenefitSource]),
  .all (f.parts.filterMap fun p => if p.land.id != part then
    some (.deny (.fact "Reallast gereicht dem anderen Teil zum Vorteil" p.gainsSpecialBenefit [soleBenefitSource])) else none),
  .fact "Alle Teilgrundstücke wurden auf einen Vorteil untersucht" (completedProof f.allPartsIdentified) [soleBenefitSource]]

def BenefitedPartition.anyUniqueBenefit (f : BenefitedPartition) : Guard :=
  let knownBenefits := f.parts.filter (fun p => p.gainsSpecialBenefit == .yes)
  if knownBenefits.length ≥ 2 then .check "Nur einer der Grundstücksteile ist begünstigt" false
  else .any (f.parts.map (fun p => f.uniqueBenefit p.land.id) ++
    [.fact "Ein weiteres Teilgrundstück könnte allein begünstigt sein" (absentEvidence f.allPartsIdentified) [soleBenefitSource]])

def BenefitedPartition.ordinaryContinuation (f : BenefitedPartition) (part : String) : Guard := .all [
  f.scope, f.hasPart part, .deny f.anyUniqueBenefit]

def BenefitedPartition.initialEntitlement (f : BenefitedPartition) (part : String) : Guard := .all [
  f.scope, f.hasPart part, .any [.deny f.anyUniqueBenefit, f.uniqueBenefit part]]

def continuedForPartRule (f : BenefitedPartition) (part : String) : Branch String :=
  branch "benefit-continues-under-general-division-rule" [benefitContinuesSource] part
    "Mit der Teilung besteht die Reallast nach der allgemeinen Regel für dieses bezeichnete Teilgrundstück fort."
    (f.ordinaryContinuation part) (some f.divided.atTime)

def soleBenefitedPartRule (f : BenefitedPartition) (part : String) : Branch String :=
  branch "benefit-continues-for-only-benefited-part" [soleBenefitSource] part
    "Die Reallast bleibt mit diesem allein begünstigten Teilgrundstück verbunden."
    (.all [f.scope, f.uniqueBenefit part]) (some f.divided.atTime)

structure BenefitedPayment where
  partition : BenefitedPartition
  installment : Installment
  holderOfPart : OwnerPeriod
  noReallocationBeforeMaturity : Evidence := .unknown
  deriving Repr

def BenefitedPayment.base (f : BenefitedPayment) (source : String) : Guard :=
  let p := f.installment
  let div := f.partition
  .all [p.maturity p.charge.asOf source, div.initialEntitlement f.holderOfPart.parcel,
    .check "Einzelleistung gehört zu derselben Reallast und zum selben geprüften Norm- und Zeitkontext"
      (p.charge.id == div.charge.id && p.charge.plot.id == div.charge.plot.id && p.charge.asOf == div.charge.asOf &&
        f.holderOfPart.owner == p.beneficiary),
    observed div.divided p.due.atTime "Vor der Fälligkeit durchgeführte Teilung des begünstigten Grundstücks" [source],
    if div.divided.atTime == p.due.atTime && !sameEvent div.divided p.due then
      .fact "Teilung des begünstigten Grundstücks ist bei Eintritt der Fälligkeit rechtlich bereits vollzogen" .unknown [source]
    else .top,
    .fact "Bis zur Fälligkeit ist die fortgesetzte Berechtigung dieses Teils noch im geprüften Verteilungsregime"
      f.noReallocationBeforeMaturity [source],
    f.holderOfPart.holdsAt p.due p.charge.asOf source]

def BenefitedPayment.scope (f : BenefitedPayment) (source : String) : Guard :=
  .all [f.base source, f.partition.ordinaryContinuation f.holderOfPart.parcel]

structure Fraction where
  numerator : Nat
  denominator : Nat
  deriving BEq, DecidableEq, Repr

def proportionFor (p : BenefitedPayment) : Option Fraction := do
  let part ← p.partition.parts.find? (fun part => part.land.id == p.holderOfPart.parcel)
  let total := p.partition.parts.foldl (fun size part => size + part.sizeInCommonUnits) 0
  if total > 0 then some ⟨part.sizeInCommonUnits, total⟩ else none

def proportionalInstallmentRule (p : BenefitedPayment) (isDivisible : Evidence) : Branch String :=
  let source := proportionalSource
  let ratio := proportionFor p
  let rendered := match ratio with
    | some size => s!"{size.numerator}/{size.denominator}"
    | none => "noch zu bestimmender Bruchteil"
  branch "divisible-installment-in-proportion-to-size" [source] p.installment.id
    s!"Für {p.holderOfPart.owner} beträgt der Flächenanteil an dieser teilbaren Leistung {rendered}."
    (.all [p.scope source, .fact "Die konkret bezeichnete Leistung ist rechtlich teilbar" isDivisible [source],
      .fact "Alle Teilgrundstücke sind im Nenner enthalten" (completedProof p.partition.allPartsIdentified) [source],
      .all (p.partition.parts.map fun part => .all [
        .check "Rechtlich zugrunde gelegte Größe ist positiv" (0 < part.sizeInCommonUnits),
        .fact "Größe des Teilgrundstücks in derselben Einheit ist rechtlich festgestellt" part.legallyMeasured [source]]),
      .check "Aufteilung hat einen feststehenden positiven Nenner" ratio.isSome])

structure IndivisibleGroup where
  payment : BenefitedPayment
  otherOwners : List OwnerPeriod
  allEntitledIdentified : Evidence := .unknown
  indivisible : Evidence := .unknown
  notJointCreditors : Evidence := .unknown
  deriving Repr

def IndivisibleGroup.owners (f : IndivisibleGroup) : List String :=
  (f.payment.holderOfPart.owner :: f.otherOwners.map (·.owner)).eraseDups

def IndivisibleGroup.scope (f : IndivisibleGroup) : Guard :=
  let p := f.payment.installment
  let source := indivisibleSource
  let allOwned := f.payment.holderOfPart.parcel :: f.otherOwners.map (·.parcel)
  .all [f.payment.scope source,
    .fact "Die geschuldete konkrete Leistung ist unteilbar" f.indivisible [source],
    .fact "Mehrere Berechtigte sind im konkreten Rechtsverhältnis keine Gesamtgläubiger"
      f.notJointCreditors [source],
    .check "Weitere Teilgläubiger sind getrennt identifiziert"
      (allOwned.eraseDups.length == allOwned.length),
    .any [.check "Mindestens zwei verschiedene Berechtigte sind ausgewiesen" (f.owners.length ≥ 2),
      .fact "Ein weiterer Gläubiger könnte berechtigt sein" (absentEvidence f.allEntitledIdentified) [source]],
    .all (f.otherOwners.map fun owner => .all [
      f.payment.partition.ordinaryContinuation owner.parcel,
      owner.holdsAt p.due p.charge.asOf source])]

def IndivisibleGroup.coversAll (f : IndivisibleGroup) (claimed : List String) : Guard :=
  let source := indivisibleSource
  let partOwners := f.payment.holderOfPart.parcel :: f.otherOwners.map (·.parcel)
  .all [.fact "Vollständiger Kreis der entsprechenden Gläubiger ist festgestellt" (completedProof f.allEntitledIdentified) [source],
    .fact "Alle Teilgrundstücke der Teilung sind für die zugeordnete Leistung erfasst"
      (completedProof f.payment.partition.allPartsIdentified) [source],
    .check "Leistungsrichtung erfasst die festgestellten Berechtigten genau einmal"
      (claimed.eraseDups.length == claimed.length && f.owners.all claimed.contains),
    if f.allEntitledIdentified == .yes && f.payment.partition.allPartsIdentified == .yes then
      .all [.check "Jedes Teilgrundstück ist einer einschlägigen Eigentümerposition zugeordnet"
          (f.payment.partition.parts.all (fun p => partOwners.contains p.land.id)),
        .check "Die beabsichtigte Leistungsrichtung erfasst keine weitere Person" (claimed.all f.owners.contains)]
    else .top]

def indivisibleInstallmentRule (f : IndivisibleGroup)
    (r : OwnershipProtectionAndCoownership.DeliveryRequest) (admissible : Bool) : Branch String :=
  let source := indivisibleSource
  let aptitude (e : Evidence) := Guard.fact "Geschuldete Sache eignet sich zur Hinterlegung" e [source]
  let (label, condition) := match r with
    | .toAll names => ("Leistung an alle gemeinschaftlich", f.coversAll names)
    | .toOne _ => ("Leistung an nur eine Person", .check "Leistungsrichtung ist gemeinschaftlich" false)
    | .depositForAll names suitable => ("Hinterlegung der Sache für alle", .all [f.coversAll names, aptitude suitable])
    | .toCourtAppointedCustodian suitable =>
      ("Ablieferung an einen gerichtlich zu bestellenden Verwahrer", .deny (aptitude suitable))
    | .toCustodian person suitable appointed =>
      ("Ablieferung an den bezeichneten gerichtlichen Verwahrer", .all [
        .check "Gerichtlicher Verwahrer ist konkret bezeichnet" !person.isEmpty, .deny (aptitude suitable),
        .fact "Person ist für die konkrete Sache gerichtlich bestellt" appointed [source]])
  branch (if admissible then "permitted-direction-for-indivisible-performance" else "excluded-direction-for-indivisible-performance")
    [source] f.payment.installment.id
    (if admissible then s!"Die Leistungsrichtung ({label}) ist im geprüften Fall über § 432 zulässig."
     else s!"Die Leistungsrichtung ({label}) ist im geprüften Fall über § 432 gesperrt.")
    (.all [f.scope, if admissible then condition else .deny condition])

structure FactConcerningOneCreditor where
  action : Occurrence
  affected : String
  other : String
  onlyMattersForAffected : Evidence := .unknown
  deriving Repr

def individualCreditorFactRule (f : IndivisibleGroup) (a : FactConcerningOneCreditor) : Branch String :=
  let source := indivisibleSource
  branch "individual-fact-does-not-affect-other-creditor" [source] f.payment.installment.id
    s!"Eine allein {a.affected} betreffende Tatsache wirkt weder für noch gegen {a.other}."
    (.all [f.scope, observed a.action f.payment.installment.charge.asOf "Einzelne gläubigerbezogene Tatsache" [source],
      .check "Zwei verschiedene Berechtigte derselben Einzelleistung sind zugeordnet"
        (a.affected != a.other && f.owners.contains a.affected && f.owners.contains a.other),
      .fact "Tatsache ist allein bei diesem Berechtigten eingetreten und betrifft gerade ihn" a.onlyMattersForAffected [source]])

structure ExerciseAfterDivision where
  payment : BenefitedPayment
  specifiedExercise : String
  uncertaintyAfterConstruction : Evidence := .unknown
  additionallyBurdensServientOwner : Evidence := .unknown
  deriving Repr

def exerciseAfterDivisionRule (f : ExerciseAfterDivision) (prohibited : Bool) : Branch String :=
  let source := noAggravationSource
  let aggravates := Guard.fact "Die geprüfte Ausübung wird für den Eigentümer des belasteten Grundstücks beschwerlicher"
    f.additionallyBurdensServientOwner [source]
  branch (if prohibited then "more-onerous-exercise-barred-in-doubt" else "no-added-burden-in-exercise")
    [source] f.payment.installment.id
    (if prohibited then "Bei verbleibendem Auslegungszweifel ist diese beschwerlichere Ausübung gesperrt."
    else "Bei verbleibendem Auslegungszweifel hält diese Ausübung die gesetzliche Grenze ohne zusätzliche Belastung ein.")
    (.all [f.payment.base source, .check "Konkrete Ausübung ist bestimmt" !f.specifiedExercise.isEmpty,
      .fact "Nach rechtlicher Auslegung verbleibt ein Zweifel zum Ausübungsumfang im Teilungsfall"
        f.uncertaintyAfterConstruction [source],
      if prohibited then aggravates else .deny aggravates])

inductive DeclarationRecipient where
  | registry (office : String)
  | other (person : String)
  | unknown | disputed
  deriving Repr

structure SelectionDeclaration where
  delivered : Occurrence
  matter : String
  right : String
  person : String
  chosePart : String
  recipient : DeclarationRecipient
  legallyEffectiveDeclaration : Evidence := .unknown
  deriving Repr

structure SelectionEntry where
  registered : LandRegisterTransactions.RegisterRecord
  right : String
  chosenPart : String
  deriving Repr

structure SelectionBinding where
  becameBinding : Occurrence
  matter : String
  declarationId : String
  legallyIrrevocableWhenRequired : Evidence := .unknown
  deriving Repr

structure PartSelection where
  partition : BenefitedPartition
  chosenPart : String
  matter : LandRegisterTransactions.Matter
  declarantLegallyAuthorized : Evidence := .unknown
  declaration : Record SelectionDeclaration := {}
  entry : Record SelectionEntry := {}
  burdens : LandRegisterTransactions.BurdensAssessment := {}
  binding : Record SelectionBinding := {}
  application : Record LandRegisterTransactions.RegisterApplication := {}
  laterRestriction : Record LandRegisterTransactions.RestrictionEvent := {}
  declarationCancelledBeforeRestriction : Evidence := .unknown
  deriving Repr

def PartSelection.scope (f : PartSelection) : Guard :=
  let c := f.partition.charge
  .all [f.partition.initialEntitlement f.chosenPart, f.matter.identified,
    .check "Bestimmung bezeichnet genau die Reallast am belasteten Grundstück und den bisherigen Berechtigten"
      (f.matter.parcel == c.plot.id && f.matter.asOf == c.asOf && f.matter.holder == f.partition.originalHolder),
    .fact "Berechtigter darf die konkrete Zuordnung zu diesem Teilgrundstück bestimmen"
      f.declarantLegallyAuthorized [selectionSource]]

def PartSelection.deliveredAt (f : PartSelection) (time : Tick) : Guard :=
  let source := selectionReceiverSource
  f.declaration.guard "Bestimmung gegenüber dem zuständigen Grundbuchamt" [source] fun a => .all [
    f.partition.charge.beforeEvent a.delivered source,
    observed a.delivered time "Deutlich diesem Vorgang zugeordneter Zugang der Bestimmung beim genannten Empfänger" [source],
    .check "Empfangene Erklärung bezeichnet genau den Berechtigten, die Reallast und den gewählten Teil"
      (a.matter == f.matter.id && a.right == f.partition.charge.id && a.person == f.matter.holder && a.chosePart == f.chosenPart),
    noLaterThan f.partition.divided a.delivered
      "Bestimmung folgte rechtlich auf die Teilung oder ist demselben Vorgang zugeordnet" source,
    (match a.recipient with
      | .registry office => .check "Erklärung ging an das für diese Bestimmung zuständige Grundbuchamt"
          (office == f.matter.registry)
      | .other _ => .check "Empfänger ist das Grundbuchamt" false
      | .unknown => .fact "Empfangendes Grundbuchamt ist bekannt" .unknown [source]
      | .disputed => .fact "Empfangendes Grundbuchamt ist bekannt" .disputed [source]),
    .fact "Die Bestimmung ist als rechtlich wirksame Erklärung belegt" a.legallyEffectiveDeclaration [source]]

def PartSelection.completedAt (f : PartSelection) (time : Tick) : Guard :=
  let source := selectionEntrySource
  f.entry.guard "Eintragung der Bestimmung in das Grundbuch" [source] fun e => .all [
    f.partition.charge.beforeEvent e.registered.observation source,
    e.registered.guard f.matter .entry time source,
    .check "Eintragung betrifft dieselbe ausgewählte Fläche und Reallast"
      (e.right == f.partition.charge.id && e.chosenPart == f.chosenPart),
    f.deliveredAt e.registered.observation.atTime,
    f.declaration.guard "Zeitlicher Bezug der Bestimmung zur notwendigen Eintragung" [source] (fun a =>
      if a.delivered.atTime == e.registered.observation.atTime && !sameEvent a.delivered e.registered.observation then
        .fact "Die Bestimmung lag rechtlich bei der gleich datierten Eintragung bereits vor" .unknown [source]
      else .top)]

def PartSelection.consentsAt (f : PartSelection) (time : Tick) (entry : Option Occurrence := none) : Guard :=
  let source := selectionThirdRightsSource
  let d : LandRegisterTransactions.AffectedDisposition :=
    .contentChange { matter := f.matter, operation := .changeContent f.partition.charge.id }
  let relevant (b : LandRegisterTransactions.ThirdBurden) : Guard := .all [
    .check "Inhaber und Drittrecht im konkreten Teilungsvorgang sind bestimmt"
      (!b.right.isEmpty && !b.holder.isEmpty && b.holder != f.matter.holder),
    .fact "Das Drittrecht besteht als Belastung im genau geprüften Vorgang" b.burdenExistsForThisDisposition [source],
    match b.position with
    | .directlyOnRight => .top
    | .onDominantParcel plot => .all [
      .any [.check "Belastetes begünstigtes Grundstück ist das Grundstück vor der Teilung"
          (plot == f.partition.originalBenefitedParcel), f.partition.hasPart plot],
      .fact "Drittrecht knüpft an das Eigentum des in dieser Bestimmung begünstigten Grundstücks an"
        b.benefitedOwnerOfOtherParcel [source],
      .fact "Drittrecht am begünstigten Grundstück wird im rechtlichen Umfang berührt" b.thirdRightAffected [source]]]
  .all (.fact "Alle erheblichen Drittbelastungen des Rechts und des begünstigten Eigentums sind festgestellt"
    (completedProof f.burdens.allRelevantIdentified) [source] :: f.burdens.identified.map fun right =>
      .any [.deny (relevant right), .all [LandRegisterTransactions.thirdConsentAt d right time,
        match entry with
        | none => .top
        | some registered =>
          right.consent.guard "Rechtliche Reihenfolge von erforderlicher Zustimmung und Eintragung" [source] fun consent =>
            noLaterThan consent.observation registered "Die Drittzustimmung liegt rechtlich bei der Eintragung bereits vor" source]])

def PartSelection.restrictionOf (f : PartSelection) (r : LandRegisterTransactions.RestrictionEvent)
    (time : Tick) : Guard :=
  let source := selectionThirdRightsSource
  .all [observed r.observation time "Auf diese Bestimmung bezogene Verfügungsbeschränkung" [source],
    .check "Beschränkung betrifft dieselbe Person und denselben Vorgang"
      (r.matter == f.matter.id && r.restrictedPerson == f.matter.holder),
    .fact "Die konkrete Verfügungsbeschränkung betrifft diese Bestimmung" r.affectsThisDisposition [source]]

def PartSelection.protected (f : PartSelection) (r : LandRegisterTransactions.RestrictionEvent)
    (time : Tick) : Guard :=
  let source := selectionThirdRightsSource
  let limit := r.observation.atTime
  .all [f.restrictionOf r time, f.partition.charge.beforeEvent r.observation source,
    f.binding.guard "Rechtlich bindende Bestimmung im Sinne der Verweisung auf § 878" [source] (fun b => .all [
      observed b.becameBinding limit "Für den Berechtigten eingetretene Bindung an die konkrete Bestimmung" [source],
      .check "Bezeichnete Bindung ist vor der Beschränkung eingetreten"
        (b.matter == f.matter.id && b.becameBinding.atTime < limit),
      .fact "Bindungswirkung gerade der bezeichneten Erklärung ist rechtlich festgestellt"
        b.legallyIrrevocableWhenRequired [source],
      f.declaration.guard "Bezeichnete Erklärung als Grundlage der Bindung" [source] (fun a =>
        .all [f.deliveredAt b.becameBinding.atTime,
          .check "Bindungsbeleg bezieht sich auf genau die zugestellte Bestimmung"
            (b.declarationId == a.delivered.name)])]),
    f.application.guard "Erforderlicher Eintragungsantrag im selben Grundbuchvorgang" [source] (fun a => .all [
      observed a.observation limit "Beim Grundbuchamt gestellter Antrag" [source],
      .check "Passender Antrag wurde vor der Beschränkung beim zuständigen Amt gestellt"
        (a.matter == f.matter.id && a.registry == f.matter.registry && a.action == .entry && a.observation.atTime < limit),
      .fact "Eintragungsantrag ist nach dem einschlägigen Verfahrensrecht wirksam gestellt"
        a.effectiveApplication [source]]),
    .deny (.fact "Die einmal bindende Erklärung ist vor dem maßgeblichen Zeitpunkt erloschen"
      f.declarationCancelledBeforeRestriction [source])]

def PartSelection.clearOfRestrictionAt (f : PartSelection) (registration : Occurrence) : Guard :=
  let source := selectionThirdRightsSource
  let impediment := f.laterRestriction.guard "Relevante Beschränkung spätestens bei der Eintragung" [source] fun r => .all [
    f.restrictionOf r registration.atTime,
    if r.observation.atTime == registration.atTime && !sameEvent r.observation registration then
      .fact "Anderes gleich datiertes Beschränkungsereignis lag rechtlich vor der Eintragung" .unknown [source]
    else .top]
  .any [.deny impediment, f.laterRestriction.guard "Schutz der bindenden Bestimmung nach § 878 entsprechend"
    [source] (fun r => f.protected r registration.atTime)]

def declarationToRegistryRule (f : PartSelection) : Branch String :=
  let source := selectionReceiverSource
  branch "selection-declared-to-registry" [source] f.chosenPart
    "Die konkrete Bestimmung über den ausgewählten Teil ist dem zuständigen Grundbuchamt gegenüber erklärt."
    (.all [f.scope, f.deliveredAt f.matter.asOf]) (f.declaration.selected.map (·.delivered.atTime))

def designationPowerRule (f : PartSelection) : Branch String :=
  branch "beneficiary-may-designate-one-part" [selectionSource] f.chosenPart
    "Der bezeichnete Berechtigte kann bestimmen, dass die Reallast nur mit dem ausgewählten Teilgrundstück verbunden sein soll."
    (f.scope)

def selectionProtectionRule (f : PartSelection) : Branch String :=
  let source := selectionThirdRightsSource
  branch "selection-preserved-despite-later-restriction" [source] f.chosenPart
    "Die erst nach Bindung und Antrag eingetretene Verfügungsbeschränkung hindert diese Bestimmung aus diesem Grund nicht."
    (.all [f.scope, f.laterRestriction.guard "Eintritt der konkret zugeordneten Beschränkung" [source]
      (fun r => f.protected r f.matter.asOf)]) (f.laterRestriction.selected.map (·.observation.atTime))

def PartSelection.effectiveAt (f : PartSelection) (time : Tick) : Guard :=
  let source := selectionEntrySource
  .all [f.scope, f.completedAt time,
    f.entry.guard "Eintragungszeit und bis dahin wirksame Voraussetzungen der Bestimmung" [source] fun e =>
      .all [f.consentsAt e.registered.observation.atTime (some e.registered.observation),
        f.clearOfRestrictionAt e.registered.observation]]

def selectionRule (f : PartSelection) : Branch String :=
  branch "selection-binds-charge-to-chosen-part" [selectionSource, selectionEntrySource, selectionThirdRightsSource] f.chosenPart
    "Die Reallast ist mit Eintritt der wirksamen Eintragung ausschließlich dem ausgewählten Teilgrundstück zugeordnet."
    (f.effectiveAt f.matter.asOf) (f.entry.selected.map (·.registered.observation.atTime))

structure BenefitedPartSale where
  partition : BenefitedPartition
  soldPart : String
  retainedPart : String
  seller : String
  buyer : String
  conveyance : Occurrence
  effectiveTransfer : Evidence := .unknown
  sellerKeepsRetainedPart : Evidence := .unknown
  selection : Record PartSelection := {}
  deriving Repr

def retainedAfterSaleRule (f : BenefitedPartSale) : Branch String :=
  let source := retainedSource
  let div := f.partition
  let priorDesignation := f.selection.guard "Vor der Veräußerung zu berücksichtigende wirksame Bestimmung" [source] fun d => .all [
    .check "Bestimmung betrifft dieselbe Reallast, Teilung und Akte"
      (d.partition.charge.id == div.charge.id && d.partition.charge.plot.id == div.charge.plot.id &&
        d.partition.originalBenefitedParcel == div.originalBenefitedParcel && d.matter.asOf == div.charge.asOf &&
        sameEvent d.partition.divided div.divided),
    d.effectiveAt f.conveyance.atTime,
    d.entry.guard "Zeitlich zugeordneter Grundbuchvollzug der Bestimmung" [source] (fun e =>
      if e.registered.observation.atTime == f.conveyance.atTime && !sameEvent e.registered.observation f.conveyance then
        .fact "Eintragung der Bestimmung liegt rechtlich vor dem gleich datierten Vollzug der Veräußerung" .unknown [source]
      else .top)]
  branch "kept-part-retains-charge-after-sale" [source] f.retainedPart
    "Bei wirksamer Veräußerung ohne vorrangig zu berücksichtigende Bestimmung bleibt die Reallast mit dem behaltenen Teil verbunden."
    (.all [div.ordinaryContinuation f.retainedPart, div.ordinaryContinuation f.soldPart,
      div.charge.beforeEvent f.conveyance source,
      .check "Veräußerer, Erwerber und die beiden konkret betroffenen Teile sind identifiziert"
        (f.seller == div.originalHolder && !f.buyer.isEmpty && f.seller != f.buyer && f.soldPart != f.retainedPart),
      noLaterThan div.divided f.conveyance "Teilung ist rechtlich vor oder mit der Veräußerung vollzogen" source,
      observed f.conveyance div.charge.asOf "Dinglich vollzogene Veräußerung des Teilgrundstücks" [source],
      .fact "Nachgewiesener Rechtsübergang hat den veräußerten Teil zum Gegenstand" f.effectiveTransfer [source],
      .fact "Der andere bezeichnete Teil verbleibt im Eigentum des bisherigen Berechtigten"
        f.sellerKeepsRetainedPart [source],
      .deny priorDesignation]) (some f.conveyance.atTime)

inductive RightAction where
  | separateFromLand | conveyWithLand | linkToLand | transferCharge | encumberCharge | transferInstallment
  | outside | unknown | disputed
  deriving BEq, Repr

def RightAction.test (f : RightAction) (expected : RightAction) (source : String) : Guard :=
  match f with
  | .unknown => .fact "Art der konkret geplanten Verfügung über Reallast oder Einzelleistung ist bestimmt" .unknown [source]
  | .disputed => .fact "Art der konkret geplanten Verfügung über Reallast oder Einzelleistung ist bestimmt" .disputed [source]
  | known => .check "Gegenstand des Vorgangs entspricht der konkret geprüften Verfügung" (known == expected)

structure ChargeAction where
  charge : Charge
  action : RightAction
  label : String
  occurred : Occurrence
  exercisingHolder : String
  holderAuthorizedForThisPosition : Evidence := .unknown
  deriving Repr

def ChargeAction.scope (f : ChargeAction) (source : String) : Guard := .all [
  f.charge.beforeEvent f.occurred source,
  observed f.occurred f.charge.asOf "Geprüfte Verfügung über die konkret bezeichnete Rechtsposition" [source],
  .check "Rechtsvorgang und handelnde Person sind bezeichnet" (!f.label.isEmpty && !f.exercisingHolder.isEmpty),
  .fact "Person ist für diese konkrete Reallast als Berechtigter festgestellt" f.holderAuthorizedForThisPosition [source]]

def inseparableAppurtenantRule (f : ChargeAction) : Branch String :=
  let source := inseparableSource
  branch "appurtenant-charge-inseparable-from-benefited-land" [source] f.charge.id
    "Die subjektiv-dingliche Reallast kann vom Eigentum am begünstigten Grundstück nicht getrennt werden."
    (.all [f.scope source, f.action.test .separateFromLand source, f.charge.beneficiaries.boundParcel f.charge.plot source])

def personalChargeCannotLinkRule (f : ChargeAction) : Branch String :=
  let source := cannotLinkSource
  branch "personal-charge-cannot-be-linked-to-land" [source] f.charge.id
    "Die subjektiv-persönliche Reallast kann nicht mit dem Eigentum am bezeichneten Grundstück verbunden werden."
    (.all [f.scope source, f.action.test .linkToLand source,
      .fact "Reallast besteht zugunsten einer bestimmten Person" f.charge.beneficiaries.personal [source]])

structure DisposalOfPersonalCharge where
  disposal : ChargeAction
  installment : Installment
  individualClaimNotAssignable : Evidence := .unknown
  deriving Repr

def chargeDisposalBarRule (f : DisposalOfPersonalCharge) (encumbrance : Bool) : Branch String :=
  let source := assignmentBarSource
  let action := f.disposal
  branch (if encumbrance then "personal-charge-encumbrance-barred" else "personal-charge-transfer-barred")
    [source] action.charge.id
    (if encumbrance then "Das Stammrecht kann wegen der fehlenden Übertragbarkeit der zugeordneten Einzelleistung nicht belastet werden."
     else "Das Stammrecht kann wegen der fehlenden Übertragbarkeit der zugeordneten Einzelleistung nicht veräußert werden.")
    (.all [action.scope source, action.action.test (if encumbrance then .encumberCharge else .transferCharge) source,
      .fact "Reallast ist zugunsten einer bestimmten Person bestellt" action.charge.beneficiaries.personal [source],
      f.installment.scope source,
      .check "Die nicht übertragbare Einzelleistung gehört zu diesem Stammrecht und derselben Prüfung"
        (f.installment.charge.id == action.charge.id && f.installment.charge.plot.id == action.charge.plot.id &&
          f.installment.charge.asOf == action.charge.asOf),
      .fact "Gerade der Anspruch auf diese einzelne Leistung ist rechtlich nicht übertragbar"
        f.individualClaimNotAssignable [source]])

inductive CalendarMaturity where
  | noFixedCalendarMaturity
  | legallyFixed (elapsedPaymentDay : Tick) (appliesToThisCharge : Evidence)
  | unknown | disputed
  deriving Repr

structure ExclusionWindow where
  lastEntry : Occurrence
  lastRelevantForThisCharge : Evidence := .unknown
  paymentBoundary : CalendarMaturity := .unknown
  legallyStartsAt : Option Tick := none
  firstExpiredAt : Option Tick := none
  legalTenYearsConfirmed : Evidence := .unknown
  acknowledgedUnderSection212InWindow : Evidence := .unknown
  right : String
  parcel : String
  deriving Repr

def ExclusionWindow.expiredAt (w : ExclusionWindow) (c : Charge) (review : Tick) : Guard :=
  let source := exclusionSource
  .all [observed w.lastEntry review "Letzte einschlägige Grundbucheintragung zur Reallast" [source],
    .check "Fristakte und letzte Grundbucheintragung betreffen genau diese Reallast und dieses Grundstück"
      (w.right == c.id && w.parcel == c.plot.id),
    .check "Letzte einschlägige Eintragung liegt frühestens bei der Bestellung"
      (c.entered.atTime ≤ w.lastEntry.atTime),
    .fact "Die Eintragung ist rechtlich die letzte einschlägige Eintragung zu diesem Recht"
      w.lastRelevantForThisCharge [source],
    .fact "Frist von zehn Jahren ist mit Beginn und Ablauf für den konkreten Fall rechtlich ermittelt"
      w.legalTenYearsConfirmed [source],
    knownTime w.legallyStartsAt "Rechtlich bestimmter Beginn der Zehnjahresfrist" source (fun start => .all [
      .check "Frist beginnt frühestens mit der letzten einschlägigen Eintragung" (w.lastEntry.atTime ≤ start),
      (match w.paymentBoundary with
        | .noFixedCalendarMaturity => .top
        | .legallyFixed day applies => .all [
          .fact "Ablauf genau des einschlägigen kalendermäßig bestimmten Zahlungstags ist rechtlich belegt" applies [source],
          .check "Fristbeginn liegt frühestens beim Ablauf des Zahlungstags" (day ≤ start)]
        | .unknown => .fact "Maßgeblichkeit einer kalendermäßig bestimmten Zahlungszeit" .unknown [source]
        | .disputed => .fact "Maßgeblichkeit einer kalendermäßig bestimmten Zahlungszeit" .disputed [source]),
      knownTime w.firstExpiredAt "Erste rechtliche Zeitmarke nach Ablauf der Zehnjahresfrist" source (fun expired =>
        .check "Erste Zeitmarke nach Fristablauf liegt nach Beginn und ist erreicht" (start < expired && expired ≤ review))]),
    .deny (.fact "Eigentümer hat dieses Recht innerhalb der Frist in einer nach § 212 Abs. 1 Nr. 1 geeigneten Weise anerkannt"
      w.acknowledgedUnderSection212InWindow [source])]

structure ExclusionOrder where
  becameFinal : Occurrence
  proceeding : String
  right : String
  parcel : String
  finalAndOperative : Evidence := .unknown
  deriving Repr

structure HolderExclusion where
  charge : Charge
  proceeding : String
  unknownHolder : Evidence := .unknown
  window : ExclusionWindow
  order : Record ExclusionOrder := {}
  deriving Repr

def HolderExclusion.scope (f : HolderExclusion) (time : Tick) : Guard :=
  let source := exclusionSource
  .all [.check "Das Aufgebotsverfahren ist konkret bezeichnet" !f.proceeding.isEmpty,
    .fact "Reallast ist als subjektiv-persönliches Recht bestellt" f.charge.beneficiaries.personal [source],
    .fact "Berechtigter ist für das konkret bezeichnete Verfahren unbekannt" f.unknownHolder [source],
    f.window.expiredAt f.charge time]

def exclusionPossibleRule (f : HolderExclusion) : Branch String :=
  branch "unknown-holder-exclusion-possible" [exclusionSource] f.charge.id
    "Die bezeichnete Reallast kann im Aufgebotsverfahren entsprechend §§ 1104, 1170 ausgeschlossen werden."
    (.all [f.charge.activeAt f.charge.asOf exclusionSource, f.scope f.charge.asOf])

def exclusionExtinguishesRule (f : HolderExclusion) : Branch String :=
  let source := exclusionSource
  branch "extinction-on-final-exclusion-order" [source] f.charge.id
    "Die bezeichnete Reallast erlischt mit der Rechtskraft des konkret zugeordneten Ausschließungsbeschlusses."
    (f.order.guard "Rechtskräftiger Ausschließungsbeschluss für diese Reallast" [source] fun o => .all [
      f.charge.beforeEvent o.becameFinal source, f.scope o.becameFinal.atTime,
      observed o.becameFinal f.charge.asOf "Eintritt der Rechtskraft des Ausschließungsbeschlusses" [source],
      .check "Beschluss betrifft dieses Aufgebotsverfahren, dieses Recht und das belastete Grundstück"
        (o.proceeding == f.proceeding && o.right == f.charge.id && o.parcel == f.charge.plot.id),
      .fact "Beschluss ist für gerade dieses Recht mit dem Eintritt der Rechtskraft wirksam" o.finalAndOperative [source]])
    (f.order.selected.map (·.becameFinal.atTime))

def appurtenantExclusionBarRule (f : HolderExclusion) : Branch String :=
  let source := exclusionSource
  branch "appurtenant-charge-outside-exclusion-proceeding" [source] f.charge.id
    "Die für den jeweiligen Eigentümer des anderen Grundstücks bestellte Reallast fällt entsprechend § 1104 Abs. 2 außerhalb dieses Ausschlussverfahrens."
    (.all [f.charge.activeAt f.charge.asOf source, f.charge.beneficiaries.boundParcel f.charge.plot source])

private def event (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩
private def closed (item : α) : Record α := ⟨some item, .yes⟩
private def absent : Record α := { closed := .yes }
private def openResult (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

private def plot : Possession.Thing := ⟨"Flurstück S", .land⟩
private def dominant : Possession.Thing := ⟨"Flurstück D", .land⟩
private def north : Possession.Thing := ⟨"D-Nord", .land⟩
private def south : Possession.Thing := ⟨"D-Süd", .land⟩
private def booking := event "Eintragung Reallast" 10
private def charge : Charge := ⟨"Reallast R", plot, "O", .entireParcel, .specificPerson "G",
  ⟨"wiederkehrende Leistung L", .yes, .yes⟩, booking, 82, .assessed .yes, absent⟩
private def propertyBound : Charge := { charge with beneficiaries := .currentOwnerOf dominant "D" .yes }
private def grantMatter : LandRegisterTransactions.Matter := ⟨"Bestellungsakte R", plot.id, "O", "G", "Amt S", .yes, 82⟩
private def grantFacts : LandRegisterTransactions.AgreementFacts := {
  matter := grantMatter
  operation := .burdenLand charge.id
  agreement := closed ⟨event "Dingliche Einigung R" 6, grantMatter.id, .burdenLand charge.id, "O", "G", .yes, .yes⟩
  registration := closed ⟨booking, grantMatter.id, grantMatter.registry, .entry, .yes⟩
  statuteOtherwiseProvides := .no
  agreementContinuingAtCompletion := .yes }
private def fromRegister : Charge := { charge with foundation := .registered grantFacts .yes .yes }
private def coownership : OwnershipProtectionAndCoownership.FractionalOwnership :=
  ⟨plot, [⟨"Anteil O", "O", .yes⟩, ⟨"Anteil V", "V", .yes⟩], 10, .yes, .yes⟩
private def onShare : Charge := { charge with scopeOfLand := .coownerShare "Anteil O" coownership }
private def adjustment : Adjustment := ⟨charge, "Veränderungsabrede K", .yes, .yes, .yes, .yes⟩
private def performance : Installment := ⟨charge, "Einzelleistung L-46", .yes, event "Eintritt Fälligkeit L" 46, .yes, "G", .yes, .no⟩
private def arrears : Arrears := ⟨performance, .yes⟩
private def laterAssigned : AfterAssignment := ⟨{ performance with beneficiary := "G-neu" }, "G",
  event "Abtretung L" 35, "G-neu", "B", .yes, .yes, ⟨event "B erfährt von Abtretung" 41, 58, .yes⟩⟩

private def titleChange := event "Eigentum geht O auf B über" 30
private def oldOwner : OwnerPeriod := ⟨"O", plot.id, charge.scopeOfLand.key, event "O Eigentümer" 1, .yes,
  closed ⟨titleChange, "O", plot.id, .yes⟩⟩
private def newOwner : OwnerPeriod := ⟨"B", plot.id, charge.scopeOfLand.key, titleChange, .yes, absent⟩
private def securityMerger : IndividualSecurityAtEvent :=
  ⟨{ performance with beneficiary := "B" }, newOwner, event "B erwirbt die rückständige Einzelleistung" 53, .yes, .yes⟩
private def securityWaiver : ReleaseOfIndividualSecurity := ⟨
  ⟨performance, newOwner, event "Verzicht des G geht Eigentümer B zu" 54, .yes, .yes⟩, "G", "B", .yes, absent, absent⟩
private def thirdRight : ThirdInstallmentInterest := ⟨"Sicherheit Q", "Q", performance.id, .yes⟩
private def waivedWithConsent : ReleaseOfIndividualSecurity := {
  securityWaiver with
  relevantThirdRight := closed thirdRight
  consent := closed ⟨event "Q erklärt Zustimmung an B" 52, thirdRight.right, performance.id, "Q", "B", .yes⟩
}
private def pieceOne : OwnerPeriod := ⟨"X", "S-West", charge.scopeOfLand.key, event "X erwirbt S-West" 25, .yes, absent⟩
private def pieceTwo : OwnerPeriod := ⟨"Y", "S-Ost", charge.scopeOfLand.key, event "Y erwirbt S-Ost" 27, .yes, absent⟩
private def dividedServient : ServientPartition :=
  ⟨performance, plot.id, event "Teilung des belasteten Grundstücks" 23, .yes, .yes, .yes, pieceOne, pieceTwo⟩

private def part1 : BenefitedPart := ⟨north, 100, .yes, .yes⟩
private def part2 : BenefitedPart := ⟨south, 300, .yes, .yes⟩
private def dividedDominant : BenefitedPartition :=
  ⟨propertyBound, dominant.id, "D", event "Entstehung D-Nord und D-Süd" 22, .yes, .yes, [part1, part2], .yes⟩
private def onlyNorthBenefits : BenefitedPartition := { dividedDominant with parts := [part1, { part2 with gainsSpecialBenefit := .no }] }
private def benefitOpen : BenefitedPartition := { dividedDominant with parts := [part1, { part2 with gainsSpecialBenefit := .unknown }] }
private def northOwner : OwnerPeriod := ⟨"N", north.id, "Eigentum am Teil D-Nord",
  event "N erwirbt D-Nord" 29, .yes, absent⟩
private def southOwner : OwnerPeriod := ⟨"S", south.id, "Eigentum am Teil D-Süd",
  event "S erwirbt D-Süd" 29, .yes, absent⟩
private def splitPayment : BenefitedPayment := ⟨dividedDominant,
  { performance with charge := propertyBound, beneficiary := northOwner.owner }, northOwner, .yes⟩
private def indivisible : IndivisibleGroup := ⟨splitPayment, [southOwner], .yes, .yes, .yes⟩
private def exercise : ExerciseAfterDivision := ⟨splitPayment, "bezeichnete zusätzliche Anfahrt", .yes, .yes⟩

private def selectionMatter : LandRegisterTransactions.Matter :=
  ⟨"Zuordnungsakte A", plot.id, "D", "N", "Amt S", .yes, 82⟩
private def received := event "Amt S empfängt Auswahl D-Nord" 27
private def selectionDeclaration : SelectionDeclaration :=
  ⟨received, selectionMatter.id, charge.id, "D", north.id, .registry selectionMatter.registry, .yes⟩
private def registeredAt := event "Zuordnung D-Nord eingetragen" 37
private def selectionEntry : SelectionEntry :=
  ⟨⟨registeredAt, selectionMatter.id, selectionMatter.registry, .entry, .yes⟩, charge.id, north.id⟩
private def application : LandRegisterTransactions.RegisterApplication :=
  ⟨event "Antrag A beim Amt S" 26, selectionMatter.id, selectionMatter.registry, .entry, .yes⟩
private def binding : SelectionBinding := ⟨event "Bindung an Auswahl tritt ein" 28, selectionMatter.id, received.name, .yes⟩
private def restriction : LandRegisterTransactions.RestrictionEvent :=
  ⟨event "Verfügungsbeschränkung tritt ein" 32, selectionMatter.id, "D", .yes⟩
private def selection : PartSelection := {
  partition := dividedDominant
  chosenPart := north.id
  matter := selectionMatter
  declarantLegallyAuthorized := .yes
  declaration := closed selectionDeclaration
  entry := closed selectionEntry
  burdens := ⟨[], .yes⟩
  binding := closed binding
  application := closed application
  laterRestriction := absent
  declarationCancelledBeforeRestriction := .no
}
private def protectedSelection : PartSelection := { selection with laterRestriction := closed restriction }
private def thirdConsent : LandRegisterTransactions.ThirdPartyDeclaration :=
  ⟨event "Dritte erklärt Zustimmung" 34, selectionMatter.id, "Drittrecht Q", "Q", .registry selectionMatter.registry, .yes⟩
private def rightOnSouth : LandRegisterTransactions.ThirdBurden :=
  ⟨"Drittrecht Q", "Q", .onDominantParcel south.id, .yes, .yes, .yes, some "N", closed thirdConsent⟩
private def selectionWithConsent : PartSelection :=
  { selection with burdens := ⟨[rightOnSouth], .yes⟩ }
private def sale : BenefitedPartSale := ⟨dividedDominant, north.id, south.id, "D", "N",
  event "N erwirbt veräußerten Teil D-Nord" 49, .yes, .yes, absent⟩
private def selectionWithCoincidentConsent : PartSelection := { selectionWithConsent with
  burdens := ⟨[{ rightOnSouth with
    consent := closed { thirdConsent with observation := event "Eigene Zustimmungserklärung" 37 } }], .yes⟩ }
private def endedBeforeSale : BenefitedPartSale := { sale with partition := { dividedDominant with
  charge := { propertyBound with ends := closed ⟨event "Reallast erlischt vorher" 42, charge.id, plot.id, .yes⟩ } } }

private def disposition : ChargeAction := ⟨propertyBound, .separateFromLand, "bezeichneter Trennungsversuch",
  event "Verfügung versucht" 36, "D", .yes⟩
private def personalDisposition : ChargeAction :=
  { disposition with charge := charge, action := .linkToLand, exercisingHolder := "G" }
private def disposal : DisposalOfPersonalCharge := ⟨{ personalDisposition with action := .transferCharge }, performance, .yes⟩

private def exclusionWindow : ExclusionWindow :=
  ⟨event "Letzte Eintragung zu R" 29, .yes, .legallyFixed 35 .yes, some 35, some 70, .yes, .no, charge.id, plot.id⟩
private def exclusionOrder : ExclusionOrder :=
  ⟨event "Eintritt Rechtskraft betreffend R" 75, "Aufgebot R", charge.id, plot.id, .yes⟩
private def exclusion : HolderExclusion := ⟨charge, exclusionOrder.proceeding, .yes, exclusionWindow, closed exclusionOrder⟩

theorem contentAndAdjustmentCases :
    (chargeCreatedRule fromRegister).eventAt = some 10 ∧
    (chargeCreatedRule { fromRegister with entered := event "Andere Buchung" 10 }).guard.established false = true ∧
    (chargeContentRule { charge with terms := { charge.terms with repeatedPerformance := .no } }).guard.established false = true ∧
    (automaticAdjustmentRule adjustment).supported = true ∧
    (automaticAdjustmentRule { adjustment with extentDeterminedFromTerms := .no }).guard.established false = true ∧
    openResult (automaticAdjustmentRule { adjustment with kindDeterminedFromTerms := .unknown }) = true ∧
    (appurtenantChargeRule propertyBound).supported = true ∧
    (appurtenantChargeRule charge).guard.established false = true ∧
    (coownerShareRule onShare).supported = true ∧
    (coownerShareRule { onShare with scopeOfLand := .coownerShare "Anteil V" coownership }).guard.established false = true ∧
    (coownerShareRule { charge with scopeOfLand := .bareFraction "gedachte Hälfte" }).guard.established false = true := by decide

theorem individualInstallmentsAndPersonalLiabilityCases :
    (interestReferenceRule performance).supported = true ∧
    (arrearsTransferRule arrears false).supported = true ∧
    (arrearsTransferRule arrears true).supported = true ∧
    (arrearsTransferRule { arrears with unpaidAtReview := .no } true).guard.established false = true ∧
    (afterAssignmentRule laterAssigned).supported = true ∧
    (afterAssignmentRule { laterAssigned with performance := {
      laterAssigned.performance with due := event "Fälligkeit nach dem Folgequartal" 60 } }).guard.established false = true ∧
    openResult (furtherInterestEffectsRule performance) = true ∧
    (personalLiabilityRule performance newOwner false).eventAt = some 46 ∧
    (personalLiabilityRule performance oldOwner false).guard.established false = true ∧
    (personalLiabilityRule { performance with due := event "Frühere Fälligkeit" 26 } oldOwner false).supported = true ∧
    openResult (personalLiabilityRule { performance with due := event "Fälligkeit mit ungeklärter Reihenfolge" 30 } newOwner false) = true ∧
    (personalLiabilityRule { performance with otherPersonalLiabilityDetermined := .yes } newOwner true).supported = true ∧
    (personalLiabilityRule { performance with otherPersonalLiabilityDetermined := .yes } newOwner false).guard.established false = true ∧
    openResult (personalLiabilityRule { performance with otherPersonalLiabilityDetermined := .unknown } newOwner false) = true := by decide

theorem arrearsSecurityCases :
    (securityMergesWithOwnershipRule securityMerger .yes absent false).eventAt = some 53 ∧
    (securityMergesWithOwnershipRule securityMerger .yes (closed thirdRight) false).guard.established false = true ∧
    (securityMergesWithOwnershipRule securityMerger .yes (closed thirdRight) true).supported = true ∧
    openResult (securityMergesWithOwnershipRule securityMerger .yes {} false) = true ∧
    (waiverOfArrearsSecurityRule securityWaiver).eventAt = some 54 ∧
    (waiverOfArrearsSecurityRule waivedWithConsent).eventAt = some 54 ∧
    (waiverOfArrearsSecurityRule { waivedWithConsent with consent := absent }).guard.established false = true ∧
    (waiverOfArrearsSecurityRule { waivedWithConsent with recipient := "anderer Empfänger" }).guard.established false = true := by decide

theorem divisionAndIndividualPerformanceCases :
    (jointLiabilityOnServientPartitionRule dividedServient).supported = true ∧
    (jointLiabilityOnServientPartitionRule { dividedServient with parcelDivided := dominant.id }).guard.established false = true ∧
    (jointLiabilityOnServientPartitionRule { dividedServient with divided := event "Teilung erst nach Fälligkeit" 49 }).guard.established false = true ∧
    (continuedForPartRule dividedDominant north.id).eventAt = some 22 ∧
    (continuedForPartRule dividedDominant south.id).eventAt = some 22 ∧
    (proportionFor splitPayment) = some ⟨100, 400⟩ ∧
    (proportionalInstallmentRule splitPayment .yes).supported = true ∧
    (proportionalInstallmentRule splitPayment .no).guard.established false = true ∧
    (indivisibleInstallmentRule indivisible (.toAll ["N", "S"]) true).supported = true ∧
    (indivisibleInstallmentRule indivisible (.toOne "N") false).supported = true ∧
    (indivisibleInstallmentRule indivisible (.depositForAll ["N", "S"] .yes) true).supported = true ∧
    (indivisibleInstallmentRule indivisible (.toCourtAppointedCustodian .no) true).supported = true ∧
    (individualCreditorFactRule indivisible ⟨event "Personentatsache N" 51, "N", "S", .yes⟩).supported = true ∧
    (exerciseAfterDivisionRule exercise true).supported = true ∧
    (exerciseAfterDivisionRule { exercise with additionallyBurdensServientOwner := .no } false).supported = true ∧
    (exerciseAfterDivisionRule { exercise with uncertaintyAfterConstruction := .no } true).guard.established false = true ∧
    (soleBenefitedPartRule onlyNorthBenefits north.id).supported = true ∧
    (continuedForPartRule onlyNorthBenefits south.id).guard.established false = true ∧
    openResult (continuedForPartRule benefitOpen south.id) = true := by decide

theorem designatedAndRetainedPartCases :
    (designationPowerRule { selection with declaration := absent, entry := absent }).supported = true ∧
    (declarationToRegistryRule selection).eventAt = some 27 ∧
    (declarationToRegistryRule { selection with declaration := closed { selectionDeclaration with recipient := .other "N" } }).guard.established false = true ∧
    (selectionRule selection).eventAt = some 37 ∧
    (selectionRule { selection with entry := absent }).guard.established false = true ∧
    (selectionRule { selection with entry := closed { selectionEntry with chosenPart := south.id } }).guard.established false = true ∧
    (selectionRule selectionWithConsent).eventAt = some 37 ∧
    openResult (selectionRule selectionWithCoincidentConsent) = true ∧
    (selectionRule { selectionWithConsent with burdens := ⟨[{ rightOnSouth with consent := absent }], .yes⟩ }).guard.established false = true ∧
    (selectionRule { selectionWithConsent with burdens := ⟨[{ rightOnSouth with thirdRightAffected := .no, consent := absent }], .yes⟩ }).supported = true ∧
    (selectionProtectionRule protectedSelection).eventAt = some 32 ∧
    (selectionRule protectedSelection).eventAt = some 37 ∧
    (selectionProtectionRule { protectedSelection with entry := absent }).supported = true ∧
    (selectionRule { protectedSelection with entry := absent }).guard.established false = true ∧
    (selectionRule { protectedSelection with application := closed {
      application with observation := event "Antrag nach Beschränkung" 34 } }).guard.established false = true ∧
    (retainedAfterSaleRule sale).eventAt = some 49 ∧
    (retainedAfterSaleRule endedBeforeSale).guard.established false = true ∧
    (retainedAfterSaleRule { sale with selection := closed selection }).guard.established false = true ∧
    (retainedAfterSaleRule { sale with partition := onlyNorthBenefits }).guard.established false = true ∧
    openResult (retainedAfterSaleRule { sale with selection := {} }) = true := by decide

theorem dispositionsAndExclusionCases :
    (inseparableAppurtenantRule disposition).supported = true ∧
    (inseparableAppurtenantRule { disposition with action := .conveyWithLand }).guard.established false = true ∧
    (personalChargeCannotLinkRule personalDisposition).supported = true ∧
    (personalChargeCannotLinkRule { personalDisposition with charge := propertyBound }).guard.established false = true ∧
    (chargeDisposalBarRule disposal false).supported = true ∧
    (chargeDisposalBarRule { disposal with disposal := { disposal.disposal with action := .encumberCharge } } true).supported = true ∧
    openResult (chargeDisposalBarRule { disposal with individualClaimNotAssignable := .unknown } false) = true ∧
    (chargeDisposalBarRule { disposal with disposal := { disposal.disposal with action := .transferInstallment } } false).guard.established false = true ∧
    (exclusionPossibleRule exclusion).supported = true ∧
    (exclusionExtinguishesRule exclusion).eventAt = some 75 ∧
    (exclusionExtinguishesRule { exclusion with order := closed { exclusionOrder with finalAndOperative := .no } }).guard.established false = true ∧
    (exclusionPossibleRule { exclusion with window := { exclusionWindow with acknowledgedUnderSection212InWindow := .yes } }).guard.established false = true ∧
    (exclusionPossibleRule { exclusion with window := { exclusionWindow with legallyStartsAt := some 34 } }).guard.established false = true ∧
    (exclusionPossibleRule { exclusion with window := { exclusionWindow with right := "Andere Reallast" } }).guard.established false = true ∧
    (exclusionPossibleRule { exclusion with charge := propertyBound }).guard.established false = true ∧
    (appurtenantExclusionBarRule { exclusion with charge := propertyBound }).supported = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"RL-" ++ id, description, findings, some 82, [], issues⟩

private def creationExamples : List PackageCase := [
  demo "BESTELLUNG-WIEDERKEHREND" "O und G vereinbaren t6 die Belastung S für die konkret bezeichnete wiederkehrende Leistung. Die passende Eintragung erfolgt t10."
    [chargeContentRule fromRegister, chargeCreatedRule fromRegister],
  demo "BESTELLUNG-FALSCHE-BUCHUNG" "Die als Vollzug bezeichnete Buchung ist eine andere Eintragung am selben Tag."
    [chargeCreatedRule { fromRegister with entered := event "Andere Buchung" 10 }],
  demo "EINMALIGE-LEISTUNG" "Die konkret vorgelegte Leistungspflicht ist nachweislich einmalig."
    [chargeContentRule { charge with terms := { charge.terms with repeatedPerformance := .no } }],
  demo "AUTOMATISCHE-ANPASSUNG" "Die vereinbarte Reallastklausel passt die Leistung bei den vereinbarten Veränderungen automatisch an. Art und Umfang sind aus den Bedingungen bestimmbar."
    [automaticAdjustmentRule adjustment],
  demo "ANPASSUNG-UMFANG-UNBESTIMMT" "Die Klausel legt die Arten fest, aber der Belastungsumfang lässt sich aus den Bedingungen ausdrücklich nicht bestimmen."
    [automaticAdjustmentRule { adjustment with extentDeterminedFromTerms := .no }],
  demo "ANPASSUNG-BESTIMMBARKEIT-OFFEN" "Die Beurteilung, ob die Leistungsart aus der Klausel bestimmbar ist, steht aus."
    [automaticAdjustmentRule { adjustment with kindDeterminedFromTerms := .unknown }],
  demo "JEWEILIGER-EIGENTUEMER" "Reallast R belastet S zugunsten des jeweiligen Eigentümers von D. Die damalige Beteiligung von D als Grundstückseigentümer ist rechtlich belegt."
    [appurtenantChargeRule propertyBound],
  demo "MITEIGENTUMSANTEIL" "Zur Bestellung gehört der im Grundbuch abgegrenzte Miteigentumsanteil O am konkret belasteten Grundstück S."
    [coownerShareRule onShare, chargeCreatedRule onShare],
  demo "ABSTRAKTER-BRUCHTEIL" "Belastet werden soll lediglich eine gedachte Hälfte von S. Es gibt keinen zugeordneten Miteigentumsanteil."
    [coownerShareRule { charge with scopeOfLand := .bareFraction "gedachte Hälfte" }],
  demo "BRUCHTEIL-ANDERER-MITEIGENTUEMER" "Der bezeichnete Anteil V steht zum Zeitpunkt der Bestellung V und nicht dem bestellenden Eigentümer O zu."
    [coownerShareRule { onShare with scopeOfLand := .coownerShare "Anteil V" coownership }]]

private def performanceExamples : List PackageCase := [
  demo "VERWEIS-EINZELLEISTUNG" "L-46 ist die konkret bezeichnete einzelne wiederkehrende Leistung aus der Reallast R."
    [interestReferenceRule performance, furtherInterestEffectsRule performance],
  demo "ZINSANALOGIE-RUECKSTAND" "Die zurechenbare Einzelleistung L-46 ist fällig und steht nachweislich noch aus. Geprüft sind die Folgen für ihre Übertragung entsprechend § 1159."
    [arrearsTransferRule arrears false, arrearsTransferRule arrears true],
  demo "ZINSANALOGIE-KEIN-RUECKSTAND" "Die Einzelleistung ist fällig geworden, steht aber ausdrücklich nicht mehr aus."
    [arrearsTransferRule { arrears with unpaidAtReview := .no } true],
  demo "ZINSANALOGIE-FOLGEQUARTAL" "B erfährt t41 von der wirksamen Übertragung auf G-neu. Ende des rechtlich bestimmten Folgevierteljahrs ist t58. Geprüfte Fälligkeit t46."
    [afterAssignmentRule laterAssigned],
  demo "ZINSANALOGIE-NACH-FOLGEQUARTAL" "Bei gleicher Akte liegt die geprüfte Fälligkeit t60 hinter dem Ende des maßgeblichen Folgevierteljahrs t58."
    [afterAssignmentRule { laterAssigned with performance := {
      laterAssigned.performance with due := event "Fälligkeit nach dem Folgequartal" 60 } }],
  demo "ZINSANALOGIE-VEREINIGUNG" "Die rückständige Einzelleistung fällt t53 dem Eigentümer B zu, sodass beide Positionen zusammenfallen. Ein Drittrecht an der Einzelleistung ist ausdrücklich ausgeschlossen."
    [securityMergesWithOwnershipRule securityMerger .yes absent false],
  demo "ZINSANALOGIE-VEREINIGUNG-DRITTRECHT" "Bei derselben Vereinigung besteht nachweislich ein Recht des Q an der Einzelleistung."
    [securityMergesWithOwnershipRule securityMerger .yes (closed thirdRight) false,
      securityMergesWithOwnershipRule securityMerger .yes (closed thirdRight) true],
  demo "ZINSANALOGIE-VERZICHT-MIT-ZUSTIMMUNG" "Q erklärt t52 die einschlägige Zustimmung gegenüber B. Der Verzicht des Gläubigers G auf die dingliche Haftung für L-46 geht Eigentümer B t54 zu."
    [waiverOfArrearsSecurityRule waivedWithConsent],
  demo "ZINSANALOGIE-VERZICHT-ZUSTIMMUNG-FEHLT" "Der Verzicht ist korrekt erklärt, aber bei nachgewiesenem Drittrecht fehlt die notwendige Zustimmung."
    [waiverOfArrearsSecurityRule { waivedWithConsent with consent := absent }],
  demo "PERSOENLICHE-HAFTUNG-NACH-WECHSEL" "O veräußert S mit dinglicher Wirkung t30 an B. Die Einzelleistung wird t46 fällig, während B Eigentümer ist."
    [personalLiabilityRule performance newOwner false, personalLiabilityRule performance oldOwner false],
  demo "PERSOENLICHE-HAFTUNG-VOR-WECHSEL" "Die Einzelleistung wurde t26 während des Eigentums von O fällig. Der Eigentumswechsel an B erfolgt erst t30."
    [personalLiabilityRule { performance with due := event "Frühere Fälligkeit" 26 } oldOwner false,
      personalLiabilityRule { performance with due := event "Frühere Fälligkeit" 26 } newOwner false],
  demo "PERSOENLICHE-HAFTUNG-GLEICHE-ZEITMARKE" "Eintritt der Fälligkeit und Eigentumswechsel sind getrennt festgestellt, jeweils auf t30. Die rechtliche Reihenfolge bleibt ungeklärt."
    [personalLiabilityRule { performance with due := event "Fälligkeit mit ungeklärter Reihenfolge" 30 } newOwner false],
  demo "PERSOENLICHE-HAFTUNG-ABWEICHENDE-REGEL" "Für genau die betroffene Leistung ist wirksam eine andere persönliche Haftung bestimmt."
    [personalLiabilityRule { performance with otherPersonalLiabilityDetermined := .yes } newOwner true,
      personalLiabilityRule { performance with otherPersonalLiabilityDetermined := .yes } newOwner false],
  demo "PERSOENLICHE-HAFTUNG-ABWEICHUNG-OFFEN" "Ob eine wirksame abweichende Bestimmung für den zugeordneten Haftungsumfang besteht, bleibt offen."
    [personalLiabilityRule { performance with otherPersonalLiabilityDetermined := .unknown } newOwner false],
  demo "BELASTETES-GRUNDSTUECK-GETEILT" "Das belastete Grundstück S ist t23 geteilt. Bei Fälligkeit t46 sind X und Y die Eigentümer der weiterhin belasteten Teile."
    [jointLiabilityOnServientPartitionRule dividedServient],
  demo "BEGUENSTIGTES-GRUNDSTUECK-GETEILT-GEGENFALL" "Der konkrete Vorgang betrifft das begünstigte Grundstück D und keine Teilung des belasteten Grundstücks S."
    [jointLiabilityOnServientPartitionRule { dividedServient with parcelDivided := dominant.id }],
  demo "BELASTETES-GRUNDSTUECK-TEILUNG-SPAETER" "Die Teilung von S erfolgte erst nach Fälligkeit des konkreten Anspruchs. Geprüft ist die persönliche Haftung im Fälligkeitszeitpunkt."
    [jointLiabilityOnServientPartitionRule { dividedServient with divided := event "Teilung erst nach Fälligkeit" 49 }]
    ["Eine andere Schuldübernahme oder Haftung für ältere Rückstände ist gesondert zu prüfen."]]

private def divisionExamples : List PackageCase := [
  demo "TEILE-BLEIBEN-BEGUENSTIGT" "D wird t22 wirksam in Nord und Süd geteilt. Beide Teile ziehen Vorteil aus der Reallast auf S."
    [continuedForPartRule dividedDominant north.id, continuedForPartRule dividedDominant south.id],
  demo "TEILBARE-EINZELLEISTUNG" "Die Einzelleistung ist teilbar. Die rechtlich festgestellten Flächen im selben Maß betragen 100 und 300. N besitzt bei Fälligkeit D-Nord."
    [proportionalInstallmentRule splitPayment .yes],
  demo "UNTEILBARE-LEISTUNG-AN-ALLE" "Die Einzelleistung ist unteilbar. N und S sind mehrere Gläubiger ohne Gesamtgläubigerschaft; alle sind für diese Einzelleistung benannt."
    [proportionalInstallmentRule splitPayment .no, indivisibleInstallmentRule indivisible (.toAll ["N", "S"]) true,
      indivisibleInstallmentRule indivisible (.toOne "N") false],
  demo "UNTEILBAR-HINTERLEGUNG" "Bei derselben unteilbaren Einzelleistung ist die Sache zur Hinterlegung für beide Gläubiger geeignet."
    [indivisibleInstallmentRule indivisible (.depositForAll ["N", "S"] .yes) true],
  demo "UNTEILBAR-GERICHTLICHER-VERWAHRER" "Die Sache eignet sich nicht zur Hinterlegung. Konkret begehrt ist Ablieferung an einen gerichtlich zu bestellenden Verwahrer."
    [indivisibleInstallmentRule indivisible (.toCourtAppointedCustodian .no) true],
  demo "UNTEILBAR-PERSOENLICHE-TATSACHE" "Bei mehreren Berechtigten tritt t51 eine Tatsache ausschließlich in der Person des N ein."
    [individualCreditorFactRule indivisible ⟨event "Personentatsache N" 51, "N", "S", .yes⟩],
  demo "AUSUEBUNG-BESCHWERLICHER" "Nach Auslegung bleibt zum Ausübungsumfang ein Zweifel. Die begehrte zusätzliche Anfahrt belastet den Eigentümer von S stärker."
    [exerciseAfterDivisionRule exercise true],
  demo "AUSUEBUNG-GLEICHE-BELASTUNG" "Im Zweifelsfall ist die geplante Ausübung für den Belasteten nachweislich nicht beschwerlicher."
    [exerciseAfterDivisionRule { exercise with additionallyBurdensServientOwner := .no } false],
  demo "AUSUEBUNG-KEIN-ZWEIFEL" "Der rechtliche Inhalt ist nach Auslegung eindeutig und ein verbliebener Auslegungszweifel ausgeschlossen."
    [exerciseAfterDivisionRule { exercise with uncertaintyAfterConstruction := .no } true],
  demo "EINZIGER-VORTEIL" "Der Vorteil kommt erwiesenermaßen nur dem Teil D-Nord zugute. Süd ist als nicht begünstigt festgestellt."
    [soleBenefitedPartRule onlyNorthBenefits north.id, continuedForPartRule onlyNorthBenefits south.id],
  demo "VORTEIL-ANDEREN-TEILS-OFFEN" "Nur der Vorteil für D-Nord steht fest. Ob D-Süd ebenfalls einen Vorteil erlangt, bleibt ungeklärt."
    [continuedForPartRule benefitOpen south.id, soleBenefitedPartRule benefitOpen north.id]]

private def selectionExamples : List PackageCase := [
  demo "BESTIMMUNGSBEFUGNIS" "D darf bestimmen, dass nur D-Nord mit der Reallast verbunden sein soll. Erklärung und Eintragung stehen noch aus."
    [designationPowerRule { selection with declaration := absent, entry := absent }],
  demo "BESTIMMUNG-UND-EINTRAGUNG" "Die genau für D-Nord bestimmte Auswahlerklärung geht t27 beim zuständigen Amt ein; die passende Eintragung erfolgt t37."
    [declarationToRegistryRule selection, selectionRule selection],
  demo "BESTIMMUNG-ANDERER-EMPFAENGER" "D erklärt die Auswahl nur gegenüber dem privaten Erwerber N."
    [declarationToRegistryRule { selection with declaration := closed { selectionDeclaration with recipient := .other "N" } }],
  demo "BESTIMMUNG-EINTRAGUNG-FEHLT" "Die Auswahl wurde richtig erklärt, die passende Eintragung ist ausweislich vollständiger Akte noch nicht erfolgt."
    [declarationToRegistryRule selection, selectionRule { selection with entry := absent }],
  demo "BESTIMMUNG-FALSCHER-TEIL" "Eine Eintragung liegt vor, betrifft aber D-Süd statt des erklärten D-Nord."
    [selectionRule { selection with entry := closed { selectionEntry with chosenPart := south.id } }],
  demo "BESTIMMUNG-DRITTES-RECHT" "Ein einschlägiges am begünstigten Grundstück bestehendes Recht des Q ist durch die Umordnung betroffen. Die wirksame Zustimmung geht t34 beim Amt ein."
    [selectionRule selectionWithConsent],
  demo "BESTIMMUNG-ZUSTIMMUNG-GLEICHE-ZEITMARKE" "Die Drittzustimmung und die Eintragung sind auf t37 als verschiedene Vorgänge ohne geklärte Reihenfolge belegt."
    [selectionRule selectionWithCoincidentConsent],
  demo "BESTIMMUNG-ZUSTIMMUNG-FEHLT" "Das Recht des Q ist nachweislich betroffen. Eine einschlägige Zustimmung des Q fehlt ausdrücklich."
    [selectionRule { selectionWithConsent with burdens := ⟨[{ rightOnSouth with consent := absent }], .yes⟩ }],
  demo "BESTIMMUNG-UNBERUEHRTES-RECHT" "Q hat ein Drittrecht am begünstigten Grundstück, das von dieser Bestimmung nachweislich unberührt bleibt."
    [selectionRule { selectionWithConsent with burdens := ⟨[{ rightOnSouth with thirdRightAffected := .no, consent := absent }], .yes⟩ }],
  demo "BESTIMMUNG-BESCHRAENKUNG-NACH-BINDUNG-UND-ANTRAG" "Der Antrag geht t26 ein, die Bindungswirkung entsteht t28 und die konkrete Beschränkung t32. Die Eintragung erfolgt t37."
    [selectionProtectionRule protectedSelection, selectionRule protectedSelection],
  demo "BESTIMMUNG-BESCHRAENKUNG-OHNE-VOLLZUG" "Antrag und Bindung gehen der Beschränkung voraus. Ein abschließender Grundbuchvollzug liegt ausdrücklich noch nicht vor."
    [selectionProtectionRule { protectedSelection with entry := absent }, selectionRule { protectedSelection with entry := absent }],
  demo "BESTIMMUNG-ANTRAG-ZU-SPAET" "Der Eintragungsantrag wird erst t34 nach der konkret einschlägigen Beschränkung t32 gestellt."
    [selectionRule { protectedSelection with application := closed { application with observation := event "Antrag nach Beschränkung" 34 } }],
  demo "TEILVERAEUSSERUNG-KEINE-BESTIMMUNG" "D veräußert bei fortbestehender Reallast t49 D-Nord und behält D-Süd. Eine abweichende Bestimmung fehlt nachweislich."
    [retainedAfterSaleRule sale],
  demo "TEILVERAEUSSERUNG-REALLAST-ERLOSCHEN" "Die Reallast wurde t42 wirksam aufgehoben. Erst t49 veräußert D den benannten Teil D-Nord."
    [retainedAfterSaleRule endedBeforeSale],
  demo "TEILVERAEUSSERUNG-BESTIMMUNG-VORHER" "Vor dem Verkauf ist die Reallast wirksam dem anschließend veräußerten Teil D-Nord zugeordnet."
    [selectionRule selection, retainedAfterSaleRule { sale with selection := closed selection }],
  demo "TEILVERAEUSSERUNG-VORTEIL-NUR-VERAEUSSERTER-TEIL" "Nur der veräußerte Teil D-Nord hat einen Vorteil, D-Süd ausdrücklich nicht."
    [soleBenefitedPartRule onlyNorthBenefits north.id, retainedAfterSaleRule { sale with partition := onlyNorthBenefits }],
  demo "TEILVERAEUSSERUNG-BESTIMMUNG-OFFEN" "Die Teilveräußerung steht fest. Ob eine rechtlich maßgebliche Bestimmung getroffen wurde, bleibt offen."
    [retainedAfterSaleRule { sale with selection := {} }]]

private def disposalExamples : List PackageCase := [
  demo "SUBJEKTIV-DINGLICH-ABTRENNUNG" "Die Reallast für den jeweiligen Eigentümer von D soll isoliert vom Eigentum an D übertragen werden."
    [inseparableAppurtenantRule disposition],
  demo "SUBJEKTIV-DINGLICH-GEMEINSAMER-UEBERGANG" "Geprüft wird die Bestimmung über eine isolierte Abtrennung bei beabsichtigtem Übergang gerade mit D."
    [inseparableAppurtenantRule { disposition with action := .conveyWithLand }],
  demo "SUBJEKTIV-PERSOENLICH-VERBINDUNG" "Die für G persönlich begründete Reallast soll mit dem jeweiligen Eigentum an einem Grundstück verbunden werden."
    [personalChargeCannotLinkRule personalDisposition],
  demo "STAMMRECHT-VERAEUSSERUNG" "Der Anspruch auf die konkret zugeordnete Einzelleistung ist rechtlich unübertragbar. Geprüft wird die Veräußerung des Stammrechts."
    [chargeDisposalBarRule disposal false],
  demo "STAMMRECHT-BELASTUNG" "Der Einzelanspruch bleibt unübertragbar. Geprüft ist die Belastung des Stammrechts."
    [chargeDisposalBarRule { disposal with disposal := { disposal.disposal with action := .encumberCharge } } true],
  demo "STAMMRECHT-EINZELFORDERUNG-OFFEN" "Ob die zugeordnete Einzelforderung übertragbar ist, ist ungeklärt."
    [chargeDisposalBarRule { disposal with individualClaimNotAssignable := .unknown } false],
  demo "KEIN-STAMMRECHT-IM-GEPRUEFTEN-VORGANG" "Die rechtlich untersuchte Verfügung betrifft nur die Einzelleistung und nicht die in § 1111 Abs. 2 angesprochene Verfügung über das Stammrecht."
    [chargeDisposalBarRule { disposal with disposal := { disposal.disposal with action := .transferInstallment } } false],
  demo "UNBEKANNTER-BERECHTIGTER-FRIST-UND-RECHTSKRAFT" "Bei subjektiv-persönlicher Reallast ist der Berechtigte unbekannt. Die maßgebliche Zehnjahresfrist ist vor der Rechtskraft des einschlägigen Ausschließungsbeschlusses t75 abgelaufen."
    [exclusionPossibleRule exclusion, exclusionExtinguishesRule exclusion],
  demo "UNBEKANNTER-BERECHTIGTER-URTEIL-NICHT-RECHTSKRAEFTIG" "Die Ausschlussvoraussetzungen liegen vor. Der konkrete Beschluss ist noch nicht rechtskräftig."
    [exclusionPossibleRule exclusion, exclusionExtinguishesRule { exclusion with order := closed { exclusionOrder with finalAndOperative := .no } }],
  demo "UNBEKANNTER-BERECHTIGTER-ANERKENNUNG" "Eine einschlägige Anerkennung des Rechts durch den Eigentümer innerhalb der Zeit war nach § 212 Abs. 1 Nr. 1 rechtlich geeignet."
    [exclusionPossibleRule { exclusion with window := { exclusionWindow with acknowledgedUnderSection212InWindow := .yes } }],
  demo "UNBEKANNTER-BERECHTIGTER-ZAHLUNGSTAG" "Der rechtlich maßgebliche Zahlungstag läuft t35 ab. Für den angeblichen Fristbeginn ist t34 angegeben."
    [exclusionPossibleRule { exclusion with window := { exclusionWindow with legallyStartsAt := some 34 } }],
  demo "UNBEKANNTER-BERECHTIGTER-FREMDE-FRISTAKTE" "Die Fristangaben betreffen laut Akte eine andere Reallast."
    [exclusionPossibleRule { exclusion with window := { exclusionWindow with right := "Andere Reallast" } }],
  demo "AUSSCHLUSS-SUBJEKTIV-DINGLICHER-REALLAST" "Die sonstigen zeitlichen Angaben stimmen. Die Reallast ist zugunsten des jeweiligen Eigentümers des begünstigten Grundstücks bestellt."
    [exclusionPossibleRule { exclusion with charge := propertyBound }, appurtenantExclusionBarRule { exclusion with charge := propertyBound }]]

def package : Package := {
  id := "real-charges"
  title := "Reallasten, einzelne Leistungen und Grundstücksteilung (§§ 1105–1112 BGB)"
  cases := creationExamples ++ performanceExamples ++ divisionExamples ++ selectionExamples ++ disposalExamples
}

end GermanLegalLean.BGB.RealCharges
