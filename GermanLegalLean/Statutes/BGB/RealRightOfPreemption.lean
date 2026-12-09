import GermanLegalLean.Statutes.BGB.FindCompletion
import GermanLegalLean.Statutes.BGB.PriorityNotice

namespace GermanLegalLean.BGB.RealRightOfPreemption

open AvoidanceGrounds (Moment Observation)
open FindCompletion (Deadline)

def purposeSource := "bgb.1094.1.1.real-preemption-on-land"
def appurtenantSource := "bgb.1094.2.1.for-current-owner-of-dominant-land"
def shareSource := "bgb.1095.1.co-owner-share-only"
def accessorySource := "bgb.1096.1.accessory-included-with-sale"
def accessoryDoubtSource := "bgb.1096.2.doubt-includes-accessory"
def firstSaleSource := "bgb.1097.1.original-owner-or-heirs"
def multipleSalesSource := "bgb.1097.1.more-than-one-or-all-sales"
def contractReferenceSource := "bgb.1098.1.1.references-463-to-473"
def freeSaleSource := "bgb.1098.1.2.insolvency-freehand-sale"
def noticeEffectSource := "bgb.1098.2.1.notice-effect-against-third-parties"
def corporateSource := "bgb.1098.3.1.corresponding-corporate-transfer"
def ownerNoticeSource := "bgb.1099.1.1.new-owner-may-notify"
def reportOutcomeSource := "bgb.1099.2.1.obligated-notifies-new-owner"
def retainConsentSource := "bgb.1100.1.withhold-consent-until-reimbursed"
def retainDeliverySource := "bgb.1100.1.withhold-delivery-until-reimbursed"
def recoverPriceSource := "bgb.1100.2.paid-price-against-surrender"
def releaseBeneficiarySource := "bgb.1101.1.releases-preemptor-to-reimbursable-extent"
def releaseBuyerSource := "bgb.1102.1.buyer-released-unpaid-price"
def paidPriceFinalSource := "bgb.1102.1.buyer-no-recovery-paid-price"
def inseparableSource := "bgb.1103.1.1.appurtenant-right-inseparable"
def personalSeparateSource := "bgb.1103.2.1.personal-right-cannot-be-appurtenant"
def exclusionSource := "bgb.1104.1.1.unknown-holder-exclusion"
def extinctionSource := "bgb.1104.1.2.extinction-at-final-order"
def noAppurtenantExclusionSource := "bgb.1104.2.1.appurtenant-not-excluded"

def purchaseSource := "bgb.463.1.qualifying-third-party-contract"
def exerciseSource := "bgb.464.1.1.declaration-to-obligor"
def formSource := "bgb.464.1.2.no-purchase-form-for-declaration"
def contractSource := "bgb.464.2.1.preemption-purchase-terms"
def invalidClauseSource := "bgb.465.1.conditions-and-withdrawal-reservations"
def replacePerformanceSource := "bgb.466.1.monetary-substitute-for-side-performance"
def sideExclusionSource := "bgb.466.2.unassessable-side-performance"
def sideNotDecisiveSource := "bgb.466.2.contract-would-be-made-without-it"
def proportionalSource := "bgb.467.1.proportional-total-price"
def inseparablePackageSource := "bgb.467.2.extension-to-indivisible-items"
def securitySource := "bgb.468.1.1.security-for-deferral"
def mortgageExceptSource := "bgb.468.2.1.mortgage-exception-for-land"
def noticeDutySource := "bgb.469.1.1.prompt-notice-of-contract"
def buyerNoticeSource := "bgb.469.1.2.notification-by-buyer"
def periodsSource := "bgb.469.2.1.land-period-and-other-period"
def chosenPeriodSource := "bgb.469.2.2.fixed-period-instead"
def statutoryHeirSource := "bgb.470.1.presumed-exclusion-for-future-heir"
def processExclusionSource := "bgb.471.1.execution-and-insolvency-sale"
def entiretySource := "bgb.472.1.exercise-only-of-entire-right"
def remainingSource := "bgb.472.2.remaining-holders-may-exercise-entirety"
def personalTransferSource := "bgb.473.1.default-restrictions-on-transfer-and-inheritance"
def limitedTimeSource := "bgb.473.2.in-doubt-time-limited-right-inheritable"

private def fact (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs

private def ordered (earlier later : Observation) (strict : Bool) (refs : List String) : Guard :=
  let label := if strict then "Vorgang geht dem Bezugsvorgang voraus" else "Vorgang liegt spätestens beim Bezugsvorgang vor"
  match earlier, later with
  | .occurred a, .occurred b =>
    if strict && a.noLaterThan b && b.noLaterThan a then fact label .unknown refs
    else .check label (a.noLaterThan b)
  | .absent, _ | _, .absent => fact label .no refs
  | .disputed, _ | _, .disputed => fact label .disputed refs
  | _, _ => fact label .unknown refs

inductive BurdenedPart where
  | wholeParcel
  | share (identifier : String) (coOwnerShare : Evidence)
  | parcelArea | unknown | disputed
  deriving Repr

def BurdenedPart.guard (part : BurdenedPart) : Guard :=
  let refs := [shareSource]
  match part with
  | .wholeParcel => .top
  | .share id coOwner => .all [.check "Der Anteil ist konkret bestimmt" !id.isEmpty,
      fact "Der Bruchteil beruht auf dem Anteil eines Miteigentümers" coOwner refs]
  | .parcelArea => .bottom
  | .unknown => fact "Art der Belastung des Grundstücks oder Teilrechts" .unknown refs
  | .disputed => fact "Art der Belastung des Grundstücks oder Teilrechts" .disputed refs

inductive HolderBasis where
  | personal
  | ownershipOfOtherParcel (parcel : Possession.Thing) (beneficiaryOwns : Evidence)
  | unknown | disputed
  deriving Repr

inductive SaleCases where
  | initialOwnerOrHeirs
  | specifiedMultiple (matchesThisSale : Evidence)
  | everySale
  | unknown | disputed
  deriving Repr

structure Scope where
  right : String
  land : Possession.Thing
  burden : BurdenedPart
  holder : String
  basis : HolderBasis
  originalOwner : String
  registeredAt : Observation := .unknown
  constitutionLegallyEstablished : Evidence := .unknown
  holderEntitled : Evidence := .unknown
  applicable : Evidence := .unknown
  asOf : Moment
  saleCases : SaleCases := .unknown
  deriving Repr

private def Scope.identity (s : Scope) (refs : List String) : Guard := .all [s.land.identified,
  s.land.isKind .land purposeSource, s.burden.guard,
  .check "Vorkaufsrecht, Berechtigter und Eigentümer bei Bestellung sind konkret bezeichnet"
    (!s.right.isEmpty && !s.holder.isEmpty && !s.originalOwner.isEmpty),
  fact "Fassungs- und sachlicher Anwendungsbereich sind für die Frage festgestellt" s.applicable refs]

private def Scope.holderGuard (s : Scope) (refs : List String) : Guard := .all [
  fact "Der für die Ausübung bezeichnete Berechtigte ist für dieses Vorkaufsrecht legitimiert" s.holderEntitled refs,
  match s.basis with
  | .personal => .top
  | .ownershipOfOtherParcel parcel owns => .all [parcel.identified, parcel.isKind .land appurtenantSource,
      .check "Herrschendes und dienendes Grundstück sind verschieden" (parcel.id != s.land.id),
      fact "Berechtigter ist im maßgeblichen Zeitpunkt Eigentümer des herrschenden Grundstücks" owns refs]
  | .unknown => fact "Persönlicher oder grundstücksbezogener Inhalt der Berechtigung" .unknown refs
  | .disputed => fact "Grundlage der Berechtigung ist streitig" .disputed refs]

private def Scope.beforeEvent (s : Scope) (event : Observation) (label : String) (refs : List String) : Guard := .all [
  s.identity refs, s.holderGuard refs,
  s.registeredAt.seen s.asOf "Eintragung des bestimmten dinglichen Vorkaufsrechts" refs,
  ordered s.registeredAt event false refs,
  fact label s.constitutionLegallyEstablished refs]

private def branch (s : Scope) (id : String) (refs : List String) (outcome : String) (guard : Guard)
    (event : Observation := .unknown) (subject : String := s.right) : Branch String :=
  ⟨id, refs, subject, outcome, guard, event.when?.bind Moment.tick?⟩

def constitutionRules (s : Scope) : List (Branch String) :=
  let refs := [purposeSource]
  let appurtenant := match s.basis with
    | .ownershipOfOtherParcel parcel _ => .all [parcel.identified, parcel.isKind .land appurtenantSource,
        .check "Das begünstigte Grundstück ist vom belasteten Grundstück verschieden" (parcel.id != s.land.id)]
    | .personal => .bottom
    | .unknown => fact "Bestellung zugunsten des jeweiligen Eigentümers eines anderen Grundstücks" .unknown [appurtenantSource]
    | .disputed => fact "Grundstücksbezogene Bestellung ist streitig" .disputed [appurtenantSource]
  let share := match s.burden with
    | .share .. => s.burden.guard
    | .wholeParcel | .parcelArea => .bottom
    | .unknown => fact "Belasteter Miteigentumsanteil ist zu bestimmen" .unknown [shareSource]
    | .disputed => fact "Belasteter Miteigentumsanteil ist streitig" .disputed [shareSource]
  [branch s "1094-dingliche-encumbrance-eligible" refs
      "Das bezeichnete Grundstück kann mit dem geprüften dinglichen Vorkaufsrecht belastet werden."
      (s.identity refs),
   branch s "1094-dominant-parcel-eligible" [appurtenantSource]
      "Das Vorkaufsrecht kann zugunsten des jeweiligen Eigentümers des anderen Grundstücks bestellt werden."
      (.all [s.identity refs, appurtenant]),
   branch s "1095-legal-co-ownership-share-can-be-encumbered" [shareSource]
      "Der bezeichnete Bruchteil bildet einen zur Belastung fähigen Anteil eines Miteigentümers."
      (.all [s.identity [shareSource], share])]

inductive SaleKind where
  | ordinary | compulsoryExecution | insolvency (orderedByAdministratorFreehand : Evidence)
  | unknown | disputed
  deriving Repr

inductive HeirSaleConstruction where
  | includes | excludes | doubtAfterInterpretation | unknown | disputed
  deriving Repr

structure Sale where
  id : String
  land : String
  seller : String
  buyer : String
  representedOwnerAtSale : String
  concluded : Observation := .unknown
  substantivelyQualifiesAsPurchase : Evidence := .unknown
  sellerIsObligatedOwnerOrRepresentative : Evidence := .unknown
  withinBurdenedExtent : Evidence := .unknown
  ownerIsOriginalOwnersHeir : Evidence := .unknown
  noPriorExhaustingSale : Evidence := .unknown
  kind : SaleKind := .unknown
  buyerStatutoryHeirOfSeller : Evidence := .unknown
  madeInViewOfFutureInheritance : Evidence := .unknown
  heirSaleConstruction : HeirSaleConstruction := .unknown
  deriving Repr

private def Sale.base (s : Scope) (f : Sale) (refs : List String) : Guard := .all [
  s.beforeEvent f.concluded "Wirksames dingliches Vorkaufsrecht an diesem Gegenstand ist festgestellt" refs,
  .check "Kaufobjekt und Vertragsparteien sind bestimmt und der Schuldner ist vom Dritten verschieden"
    (!f.id.isEmpty && f.land == s.land.id && !f.seller.isEmpty && !f.buyer.isEmpty && !f.representedOwnerAtSale.isEmpty &&
      f.seller != f.buyer && s.holder != f.buyer),
  f.concluded.seen s.asOf "Kaufvertrag mit dem Dritten ist geschlossen" refs,
  fact "Kaufvertrag über den Gegenstand erfüllt die gesetzlichen Anforderungen der konkreten Kaufprüfung"
    f.substantivelyQualifiesAsPurchase refs,
  fact "Verkäufer ist für dieses Grundstück der Verpflichtete oder handelt in seiner rechtlich zugeordneten Position"
    f.sellerIsObligatedOwnerOrRepresentative refs,
  fact "Kauf betrifft den vom Vorkaufsrecht erfassten sachlichen Umfang" f.withinBurdenedExtent refs]

private def Sale.covered (s : Scope) (f : Sale) : Guard :=
  match s.saleCases with
  | .initialOwnerOrHeirs => .all [
      .any [.check "Verkauf geht vom Eigentümer bei Bestellung aus" (f.representedOwnerAtSale == s.originalOwner),
        fact "Verkauf ist dessen Erben in der rechtlich maßgeblichen Eigenschaft zugeordnet"
          f.ownerIsOriginalOwnersHeir [firstSaleSource]],
      fact "Das auf den erstmaligen erfassten Verkaufsfall beschränkte Recht ist noch nicht verbraucht"
        f.noPriorExhaustingSale [firstSaleSource]]
  | .specifiedMultiple thisSale => fact "Dieser Verkauf fällt in die mehreren wirksam bestellten Verkaufsfälle"
      thisSale [multipleSalesSource]
  | .everySale => .top
  | .unknown => fact "Reichweite hinsichtlich eines, mehrerer oder aller Verkaufsfälle" .unknown [firstSaleSource, multipleSalesSource]
  | .disputed => fact "Reichweite der zeitlichen Verkaufsfälle ist streitig" .disputed [firstSaleSource, multipleSalesSource]

private def Sale.inheritanceException (f : Sale) : Guard :=
  let refs := [statutoryHeirSource]
  .all [fact "Käufer ist gesetzlicher Erbe dieses Verkäufers" f.buyerStatutoryHeirOfSeller refs,
    fact "Verkauf erfolgte mit Rücksicht auf dessen künftiges Erbrecht" f.madeInViewOfFutureInheritance refs,
    fact "Für Verkäufe an gesetzlichen Erben ist die Ausschlussregel nach rechtlicher Auslegung einschlägig"
      (match f.heirSaleConstruction with
        | .excludes | .doubtAfterInterpretation => .yes | .includes => .no | .unknown => .unknown | .disputed => .disputed)
      refs]

private def Sale.processBar (f : Sale) : Guard :=
  let refs := [processExclusionSource]
  match f.kind with
  | .ordinary => .bottom
  | .compulsoryExecution => .top
  | .insolvency freeHand => .deny (fact "Kauf erfolgte durch den Insolvenzverwalter aus freier Hand"
      freeHand [freeSaleSource])
  | .unknown => fact "Verkauf in Vollstreckung oder Insolvenzmasse" .unknown refs
  | .disputed => fact "Einordnung der gesetzlichen Verkaufswege streitig" .disputed refs

def saleRules (s : Scope) (f : Sale) : List (Branch String) :=
  let refs := [purchaseSource]
  let base := f.base s refs
  let (coverageSource, text) := match s.saleCases with
    | .initialOwnerOrHeirs => (firstSaleSource, "Der konkrete Kauf ist vom vorgesehenen Verkaufsfall des Eigentümers bei Bestellung oder seiner Erben erfasst.")
    | _ => (multipleSalesSource, "Der konkrete Kauf ist von der Bestellung für mehrere oder alle Verkaufsfälle erfasst.")
  let freehand := match f.kind with
    | .insolvency freeHand => fact "Kauf durch Insolvenzverwalter aus freier Hand" freeHand [freeSaleSource]
    | .unknown => fact "Einordnung als Verkauf aus freier Hand" .unknown [freeSaleSource]
    | .disputed => fact "Einordnung als Verkauf aus freier Hand ist streitig" .disputed [freeSaleSource]
    | _ => .bottom
  [branch s "1098-463-to-473-for-seller-relationship" [contractReferenceSource]
      "Das Rechtsverhältnis zwischen Vorkaufsberechtigtem und Verpflichtetem bestimmt sich im geprüften Ausschnitt nach §§ 463–473."
      (s.beforeEvent f.concluded "Dingliches Vorkaufsrecht ist festgestellt" [contractReferenceSource]) f.concluded,
   branch s "463-qualifying-third-party-contract" refs
      "Der wirksame bezeichnete Drittkauf liegt als möglicher Vorkaufsfall vor." base f.concluded f.id,
   branch s "1097-sale-within-agreed-range" [coverageSource]
      text (.all [base, f.covered s]) f.concluded f.id,
   branch s "470-excluded-heir-sale" [statutoryHeirSource]
      "Das Vorkaufsrecht erstreckt sich im geprüften Umfang nach dem festgestellten Vertragsinhalt einschließlich der Zweifelsregel nicht auf den mit Rücksicht auf künftiges Erbrecht erfolgten Verkauf."
      (.all [base, f.covered s, f.inheritanceException]) f.concluded f.id,
   branch s "471-execution-or-insolvency-bars-exercise" [processExclusionSource]
      "Dieser Vollstreckungs- oder Insolvenzverkauf schließt die Ausübung im geprüften Umfang aus."
      (.all [base, f.covered s, f.processBar]) f.concluded f.id,
   branch s "1098-freehand-insolvency-sale-exception" [freeSaleSource]
      "Der Verkauf des Insolvenzverwalters aus freier Hand liegt im dinglichen Ausnahmetatbestand."
      (.all [base, f.covered s, freehand]) f.concluded f.id]

inductive AccessoryIntention where
  | included | excluded | doubtAfterInterpretation | unknown | disputed
  deriving Repr

structure AccessorySale where
  item : String
  land : String
  sale : String
  actuallySoldWithLand : Evidence := .unknown
  legallyAccessory : Evidence := .unknown
  intention : AccessoryIntention := .unknown
  deriving Repr

def accessoryRules (s : Scope) (f : Sale) (a : AccessorySale) : List (Branch String) :=
  let refs := [accessorySource]
  let basics := Guard.all [f.base s refs, f.covered s,
    .check "Zubehör, Grundstück und Kaufvertrag beziehen sich auf denselben Vorgang"
      (!a.item.isEmpty && a.item != s.land.id && a.sale == f.id && a.land == s.land.id),
    fact "Die konkret bezeichnete Sache war zum maßgeblichen Zeitpunkt Zubehör des Grundstücks" a.legallyAccessory refs,
    fact "Zubehör wird tatsächlich gemeinsam mit dem Grundstück verkauft" a.actuallySoldWithLand refs]
  let covers := Guard.fact "Zubehör ist vom festgestellten Rechtsinhalt einschließlich gesetzlicher Zweifelsregel umfasst"
    (match a.intention with | .included | .doubtAfterInterpretation => .yes | .excluded => .no
                            | .unknown => .unknown | .disputed => .disputed) refs
  let doubt := Guard.fact "Auslegungszweifel über Einbeziehung dieses Zubehörs bleibt bestehen"
    (match a.intention with | .doubtAfterInterpretation => .yes | .included | .excluded => .no
                            | .unknown => .unknown | .disputed => .disputed) [accessoryDoubtSource]
  [branch s "1096-accessory-within-scope" refs
      "Das Vorkaufsrecht erstreckt sich auf das bezeichnete mitverkaufte Zubehör."
      (.all [basics, covers]) f.concluded a.item,
   branch s "1096-include-accessory-in-doubt" [accessoryDoubtSource]
      "Im rechtlich festgestellten Auslegungszweifel gilt das mitverkaufte Zubehör als einbezogen."
      (.all [basics, doubt]) f.concluded a.item]

inductive MonetaryValue where
  | assessed (cent : Nat) | notAssessable | unknown | disputed
  deriving Repr

inductive SidePerformance where
  | none
  | required (preemptorCanPerform : Evidence) (value : MonetaryValue) (saleWouldOccurWithout : Evidence)
  | unknown | disputed
  deriving Repr

private structure SideAssessment where
  permissible : Guard
  substitute : Guard := .bottom
  excluded : Guard := .bottom
  canOmit : Guard := .bottom
  amountCent : Option Nat := none

private def SidePerformance.assessment : SidePerformance → SideAssessment
  | .none => { permissible := .top }
  | .unknown => { permissible := fact "Vereinbarung und Tragweite einer Nebenleistung" .unknown [sideExclusionSource] }
  | .disputed => { permissible := fact "Vereinbarung und Tragweite einer Nebenleistung" .disputed [sideExclusionSource] }
  | .required canPerform amount contractWithout =>
    let own := fact "Der Berechtigte kann die vereinbarte Nebenleistung selbst bewirken" canPerform [replacePerformanceSource]
    let monetary := fact "Nebenleistung lässt sich in Geld schätzen" (match amount with
      | .assessed _ => .yes | .notAssessable => .no | .unknown => .unknown | .disputed => .disputed) [replacePerformanceSource]
    let without := fact "Drittkauf wäre auch ohne diese Nebenleistung zustande gekommen"
      contractWithout [sideNotDecisiveSource]
    let substitute := Guard.all [.deny own, monetary]
    let canOmit := Guard.all [.deny own, .deny monetary, without]
    { permissible := .any [own, monetary, without]
      substitute, canOmit
      excluded := .all [.deny own, .deny monetary, .deny without]
      amountCent := match amount with | .assessed cent => some cent | _ => Option.none }

structure TotalPrice where
  totalCent : Nat
  preemptibleValueUnits : Nat
  totalValueUnits : Nat
  comparisonVerified : Evidence := .unknown
  inseparableItems : List String := []
  separationWouldDisadvantageSeller : Evidence := .unknown
  deriving Repr

structure Deferral where
  deferredCent : Nat
  assessedPartCent : Nat
  deferralAgreedForBuyer : Evidence := .unknown
  securityActuallyGivenAndSufficient : Evidence := .unknown
  mortgageOnLandAgreedForThisPart : Evidence := .unknown
  assumedMortgageDebtForThisPart : Evidence := .unknown
  deriving Repr

structure Terms where
  conditionOnNonExercise : Evidence := .unknown
  rescissionReservedForExercise : Evidence := .unknown
  side : SidePerformance := .unknown
  totalPrice : Option TotalPrice := none
  deferral : Option Deferral := none
  deriving Repr

def termRules (s : Scope) (f : Sale) (t : Terms) : List (Branch String) :=
  let refs := [invalidClauseSource]
  let base := Guard.all [f.base s refs, f.covered s, .deny f.processBar, .deny f.inheritanceException]
  let side := t.side.assessment
  let amount := match side.amountCent with
    | some cents => s!"Bei wirksamer Ausübung sind statt der Nebenleistung {cents} Cent als ihr festgestellter Wert zu entrichten."
    | none => "Bei wirksamer Ausübung ist statt der Nebenleistung ihr festgestellter Geldwert zu entrichten."
  let packageParts := match t.totalPrice with
    | none => []
    | some p =>
      let shares := Guard.all [base, .check "Gesamtpreis und Wertverhältnis sind anhand positiver Basen bestimmt"
        (0 < p.totalCent && 0 < p.preemptibleValueUnits && p.preemptibleValueUnits ≤ p.totalValueUnits),
        fact "Vergleichbare Wertgrundlagen trennen den erfassten Gegenstand vom gesamten Drittkauf"
          p.comparisonVerified [proportionalSource]]
      let extension := Guard.all [base,
        .check "Zusätzliche Sachen, die zusammen verkauft werden, sind identifiziert"
          (!p.inseparableItems.isEmpty && p.inseparableItems.all (!·.isEmpty)),
        fact "Die bezeichneten Sachen des Gesamtverkaufs lassen sich für den Verpflichteten nicht ohne Nachteil trennen"
          p.separationWouldDisadvantageSeller [inseparablePackageSource]]
      [branch s "467-proportional-price" [proportionalSource]
        s!"Bei wirksamer Ausübung beträgt der verhältnismäßige Teil des vereinbarten Gesamtpreises genau {p.totalCent * p.preemptibleValueUnits}/{p.totalValueUnits} Cent."
        shares (subject := f.id),
       branch s "467-seller-can-demand-extension" [inseparablePackageSource]
        "Der Verpflichtete kann die Erstreckung des Vorkaufs auf die konkret nicht ohne Nachteil trennbaren Sachen verlangen."
        extension (subject := f.id)]
  let installments := match t.deferral with
    | none => []
    | some d =>
      let gate := Guard.all [base, .check "Geprüfter Teil fällt in den positiv bezifferten gestundeten Kaufpreis"
        (0 < d.assessedPartCent && d.assessedPartCent ≤ d.deferredCent),
        fact "Dem Käufer wurde dieser Teil des Kaufpreises wirksam gestundet" d.deferralAgreedForBuyer [securitySource]]
      let mortgage := Guard.any [
        fact "Hypothek an gerade diesem Grundstück ist für diesen gestundeten Teil vereinbart"
          d.mortgageOnLandAgreedForThisPart [mortgageExceptSource],
        fact "Eine schon an diesem Grundstück hypothekarisch gesicherte Schuld ist für diesen Teil in Anrechnung übernommen"
          d.assumedMortgageDebtForThisPart [mortgageExceptSource]]
      let security := Guard.fact "Ausreichende Sicherheit für den betreffenden gestundeten Betrag geleistet"
        d.securityActuallyGivenAndSufficient [securitySource]
      [branch s "468-deferral-requires-security" [securitySource]
          "Die Stundung setzt für den bezeichneten Kaufpreisteil eine Sicherheitsleistung voraus."
          (.all [gate, .deny mortgage]) (subject := f.id),
       branch s "468-deferral-with-mortgage-without-security" [mortgageExceptSource]
          "Für diesen hypothekarisch gesicherten Teil greift die entsprechende gesetzliche Ausnahme von der Sicherheitsleistung."
          (.all [gate, mortgage]) (subject := f.id),
       branch s "468-deferral-available" [securitySource, mortgageExceptSource]
          "Bei wirksamer Ausübung kann der Berechtigte die Stundung für genau diesen Kaufpreisteil in Anspruch nehmen."
          (.all [gate, .any [security, mortgage]]) (subject := f.id)]
  [branch s "465-condition-ineffective-against-preemptor" refs
      "Die Bedingung, die den Kauf von der Nichtausübung abhängig macht, ist gegenüber dem Vorkaufsberechtigten unwirksam."
      (.all [base, fact "Der Drittkauf enthält diese Bedingung" t.conditionOnNonExercise refs]) f.concluded f.id,
   branch s "465-rescission-reservation-ineffective-against-preemptor" refs
      "Der für den Ausübungsfall vereinbarte Rücktrittsvorbehalt ist gegenüber dem Vorkaufsberechtigten unwirksam."
      (.all [base, fact "Der Drittkauf enthält diesen Rücktrittsvorbehalt" t.rescissionReservedForExercise refs]) f.concluded f.id,
   branch s "466-monetary-substitute-for-side-performance" [replacePerformanceSource] amount
      (.all [base, side.substitute]) (subject := f.id),
   branch s "466-unassessable-essential-side-performance-bars-exercise" [sideExclusionSource]
      "Die für den Vertrag unerlässliche, für den Berechtigten unmögliche und nicht schätzbare Nebenleistung schließt die Ausübung aus."
      (.all [base, side.excluded]) (subject := f.id),
   branch s "466-unassessable-immaterial-side-performance-omitted" [sideNotDecisiveSource]
      "Der unersetzbare Teil bleibt außer Betracht, weil der Kaufvertrag mit dem Dritten auch ohne die Nebenleistung geschlossen worden wäre."
      (.all [base, side.canOmit]) (subject := f.id)] ++ packageParts ++ installments

inductive NewOwnershipPath where
  | buyer | successorOfBuyer (successionEstablished : Evidence)
  | anotherThirdParty | unknown | disputed
  deriving Repr

inductive OwnershipTenure where
  | continuesThrough (through : Moment)
  | lostAt (time : Moment)
  | unknown | disputed
  deriving Repr

structure NewOwner where
  id : String
  person : String
  land : String
  initialSale : String
  acquired : Observation := .unknown
  legalOwnershipInExaminedScope : Evidence := .unknown
  route : NewOwnershipPath := .unknown
  tenure : OwnershipTenure := .unknown
  deriving Repr

private def NewOwner.guard (s : Scope) (f : Sale) (o : NewOwner) (time : Moment) (refs : List String) : Guard := .all [
  .check "Neuer Eigentümer, Kauf und Grundstück sind identifiziert und zugeordnet"
    (!o.id.isEmpty && !o.person.isEmpty && o.land == s.land.id && o.initialSale == f.id && o.person != s.holder &&
      o.person != f.representedOwnerAtSale),
  o.acquired.seen time "Rechtlich wirksamer Eigentumserwerb des neuen Eigentümers" refs,
  ordered f.concluded o.acquired false refs,
  fact "Die bezeichnete Person ist durch diesen Vorgang im geprüften Umfang Eigentümer geworden"
    o.legalOwnershipInExaminedScope refs]

private def NewOwner.tenureAt (o : NewOwner) (event : Observation) (asOf : Moment) (refs : List String) : Guard :=
  let label := "Eigentum derselben Person besteht im Zeitpunkt des konkret zugeordneten Vorgangs fort"
  .all [ordered o.acquired event false refs,
    match o.tenure, event with
    | .continuesThrough through, .occurred time =>
      let continued := if through.noLaterThan asOf && time.noLaterThan through then Evidence.yes else .unknown
      fact label continued refs
    | .lostAt lost, .occurred _ =>
      if lost.noLaterThan asOf then
        .all [ordered o.acquired (.occurred lost) true refs, ordered event (.occurred lost) true refs]
      else fact label .unknown refs
    | .disputed, _ | _, .disputed => fact label .disputed refs
    | _, _ => fact label .unknown refs]

inductive NoticeSender where
  | obligated | buyer | newOwner (title : NewOwner) | outside | unknown | disputed
  deriving Repr

inductive SenderAuthorityTime where
  | atReceipt
  | atLegallyAssignedEvent (time : Moment) (legallyDecisiveForThisNotice : Evidence)
  | unknown | disputed
  deriving Repr

structure SaleNotice where
  id : String
  sale : String
  sentBy : String
  addressedTo : String
  received : Observation := .unknown
  senderRole : NoticeSender := .unknown
  contentsLegallySufficient : Evidence := .unknown
  legallyPrompt : Evidence := .unknown
  authorityTime : SenderAuthorityTime := .unknown
  deriving Repr

private def SaleNotice.ownerAuthority (n : SaleNotice) (s : Scope) (f : Sale) (title : NewOwner) : Guard :=
  let refs := [ownerNoticeSource]
  match n.authorityTime with
  | .atReceipt => title.tenureAt n.received s.asOf refs
  | .atLegallyAssignedEvent whenDecisive followsLaw =>
    let event := Observation.occurred whenDecisive
    .all [fact "Dieser Vorgang ist der rechtlich maßgebliche Bezugspunkt gerade dieser Mitteilung" followsLaw refs,
      ordered f.concluded event false refs, ordered event n.received false refs,
      title.tenureAt event s.asOf refs]
  | .unknown => fact "Der rechtlich maßgebliche Zeitpunkt für die Eigentümerstellung des Mitteilenden ist offen" .unknown refs
  | .disputed => fact "Der rechtlich maßgebliche Zeitpunkt für die Eigentümerstellung des Mitteilenden ist streitig" .disputed refs

private def SaleNotice.valid (s : Scope) (f : Sale) (n : SaleNotice) (time : Moment) : Guard :=
  let refs := [noticeDutySource, buyerNoticeSource, ownerNoticeSource]
  let source := match n.senderRole with
    | .obligated => .check "Mitteilung stammt vom gesetzlichen Verpflichteten" (n.sentBy == f.seller)
    | .buyer => .check "Mitteilung stammt vom Drittkäufer" (n.sentBy == f.buyer)
    | .newOwner title => .all [.check "Mitteilender ist der nachgewiesene neue Eigentümer" (n.sentBy == title.person),
        title.guard s f time [ownerNoticeSource], n.ownerAuthority s f title]
    | .outside => .bottom
    | .unknown => fact "Mitteilender ist Verpflichteter, Drittkäufer oder neuer Grundstückseigentümer" .unknown refs
    | .disputed => fact "Mitteilungsbefugte Rolle ist streitig" .disputed refs
  .all [.check "Mitteilung entspricht diesem Kauf und richtet sich an den zugeordneten Berechtigten"
      (!n.id.isEmpty && n.sale == f.id && n.addressedTo == s.holder),
    source, n.received.seen time "Empfang der Mitteilung über den Drittkauf" refs,
    ordered f.concluded n.received false refs,
    fact "Mitteilung enthält den für den geprüften Fristlauf rechtlich ausreichenden Vertragsinhalt"
      n.contentsLegallySufficient refs]

inductive NoticePeriod where
  | statutory (purpose : Deadlines.Purpose) (holidays : Deadlines.Holidays)
  | specificallyDetermined (exclusiveEnd : Deadline) (forNotice : String) (legallyEffective : Evidence)
      (fallback : Option (Deadlines.Purpose × Deadlines.Holidays) := none)
  | specificallyDeterminedWithoutReceipt (exclusiveEnd : Deadline) (legallyEffective : Evidence)
      (fallback : Option (Deadlines.Purpose × Deadlines.Holidays) := none)
  | unknown | disputed
  deriving Repr

structure NoticeDossier where
  entries : List SaleNotice := []
  alsoEarlierNoticesKnown : Evidence := .unknown
  period : NoticePeriod := .unknown
  deriving Repr

private def statutoryBoundary (n : SaleNotice) (purpose : Deadlines.Purpose) (holidays : Deadlines.Holidays) :
    Deadline × Guard :=
  let limit := match n.received with
    | .occurred time => match (Deadlines.evaluate .statute (.period time.day .event (.months 2) purpose) holidays).firstAfter? with
      | some day => Deadline.known day
      | none => match purpose with | .disputed => .disputed | _ => .unknown
    | .disputed => .disputed | _ => .unknown
  (limit, fact "Für diesen Grundstückskauf ist die gesetzliche Zweimonatsfrist maßgeblich" .yes [periodsSource])

private def fallbackBoundary (n : SaleNotice)
    (fallback : Option (Deadlines.Purpose × Deadlines.Holidays)) : Deadline × Guard :=
  match fallback with
  | some (purpose, holidays) => statutoryBoundary n purpose holidays
  | none => (.unknown, fact "Nach unwirksamer Fristbestimmung ist die gesetzliche Frist zu ermitteln" .unknown [periodsSource])

def noticeBoundary (n : SaleNotice) (p : NoticePeriod) : Deadline × Guard :=
  match p with
  | .statutory purpose holidays => statutoryBoundary n purpose holidays
  | .specificallyDetermined boundary forNotice .yes _ => (boundary, .all [
      .check "Die anderweitig bestimmte Frist ist genau dieser Mitteilung zugeordnet" (forNotice == n.id),
      ordered n.received boundary.observation true [chosenPeriodSource]])
  | .specificallyDeterminedWithoutReceipt _ .yes _ => (.unknown, .bottom)
  | .specificallyDetermined _ _ .no fallback | .specificallyDeterminedWithoutReceipt _ .no fallback =>
    fallbackBoundary n fallback
  | .specificallyDetermined _ _ .unknown _ | .specificallyDeterminedWithoutReceipt _ .unknown _ =>
    (.unknown, fact "Die rechtliche Wirksamkeit der abweichenden Fristbestimmung ist offen" .unknown [chosenPeriodSource])
  | .specificallyDetermined _ _ .disputed _ | .specificallyDeterminedWithoutReceipt _ .disputed _ =>
    (.disputed, fact "Die Wirksamkeit der abweichenden Fristbestimmung ist streitig" .disputed [chosenPeriodSource])
  | .unknown => (.unknown, fact "Die maßgebliche gesetzliche oder festgelegte Ausübungsfrist ist zu klären" .unknown [periodsSource])
  | .disputed => (.disputed, fact "Die maßgebliche Ausübungsfrist ist streitig" .disputed [periodsSource])

private def NoticeDossier.expiredBy (s : Scope) (f : Sale) (d : NoticeDossier) (atTime : Moment) : Guard :=
  let refs := [periodsSource, chosenPeriodSource]
  let notRecorded := Guard.all [
    .deny (fact "Die frühere relevante Mitteilungsgeschichte ist vollständig erfasst" d.alsoEarlierNoticesKnown refs),
    fact "Eine frühere wirksame Mitteilung mit bereits abgelaufener Frist ist möglich" .unknown refs]
  let fromEvenEarlier := match d.period with
    | .statutory .. | .specificallyDetermined .. => notRecorded
    | .specificallyDeterminedWithoutReceipt deadline valid _ =>
      let chosen := fact "Vom Zugang unabhängige Ausübungsfrist ist wirksam festgelegt" valid refs
      .any [.all [chosen, deadline.elapsed atTime refs], .all [.deny chosen, notRecorded]]
    | .unknown => fact "Eine rechtlich bestimmte Ausübungsfrist kann bereits ohne Empfang abgelaufen sein" .unknown refs
    | .disputed => fact "Fristbestimmung ist streitig" .disputed refs
  .any (fromEvenEarlier :: d.entries.map fun n =>
    let (boundary, method) := noticeBoundary n d.period
    let alternative : Guard := match d.period with
      | .specificallyDetermined _ trigger .yes _ =>
        if n.id == trigger then .bottom else
          let earlierTrigger := match d.entries.find? (fun entry => entry.id == trigger) with
            | some anchor => Guard.all [anchor.valid s f atTime, ordered anchor.received n.received false refs]
            | none => Guard.bottom
          .all [.deny earlierTrigger,
            fact "Auswirkung einer möglicherweise früheren wirksamen Mitteilung auf die festgelegte Frist" .unknown refs]
      | _ => .bottom
    .all [n.valid s f atTime, .any [.all [method, boundary.elapsed atTime refs], alternative]])

def noticeRules (s : Scope) (f : Sale) (d : NoticeDossier) : List (Branch String) :=
  let base := Guard.all [f.base s [noticeDutySource], f.covered s, .deny f.processBar, .deny f.inheritanceException]
  [branch s "469-seller-must-notify-promptly" [noticeDutySource]
      "Der Verpflichtete hat dem Berechtigten den Inhalt des Drittkaufs unverzüglich mitzuteilen."
      base f.concluded f.id] ++
  (match d.period with
    | .specificallyDeterminedWithoutReceipt boundary valid _ =>
      [branch s "469-agreed-independent-expiry-boundary" [chosenPeriodSource]
        "Eine wirksame Bestimmung setzt die exklusive Ausübungsgrenze unabhängig von der Mitteilung fest."
        (.all [base, fact "Diese vom Zugang unabhängige Ausübungsfrist ist wirksam vereinbart" valid [chosenPeriodSource],
          match boundary with | .known _ => .top | .unknown => fact "Bestimmte Fristgrenze ist offen" .unknown [chosenPeriodSource]
                              | .disputed => fact "Bestimmte Fristgrenze ist streitig" .disputed [chosenPeriodSource]]) boundary.observation f.id]
    | _ => []) ++ d.entries.flatMap fun n =>
    let refs := match n.senderRole with
      | .obligated => [noticeDutySource]
      | .buyer => [buyerNoticeSource]
      | .newOwner _ => [ownerNoticeSource]
      | _ => [noticeDutySource, buyerNoticeSource, ownerNoticeSource]
    let valid := Guard.all [base, n.valid s f s.asOf]
    let (boundary, method) := noticeBoundary n d.period
    [branch s "469-effective-contract-notice" refs
        "Die zugeordnete Mitteilung ist rechtlich wirksam empfangen."
        valid n.received n.id,
     branch s "469-prompt-notice-performed" [noticeDutySource]
        "Die zugeordnete Mitteilung ist auch nach dem Maßstab der Unverzüglichkeit erfolgt."
        (.all [valid, fact "Dieser Empfang wahrt das gesetzliche Gebot unverzüglicher Benachrichtigung"
          n.legallyPrompt [noticeDutySource]]) n.received n.id,
     branch s "469-effective-notice-has-expiry-boundary" [periodsSource, chosenPeriodSource]
        "Die belegte Mitteilung ergibt diese exklusive Ausübungsgrenze. Eine frühere wirksame Mitteilung kann eine frühere Grenze setzen."
        (.all [valid, method, match boundary with
          | .known _ => .top
          | .unknown => fact "Kalendergrenze und gegebenenfalls Feiertagsverschiebung sind zu bestimmen" .unknown [periodsSource]
          | .disputed => fact "Kalendergrenze ist streitig" .disputed [periodsSource]]) boundary.observation n.id]

inductive MemberChoice where
  | joined | rightExpired | didNotExercise | unknown | disputed
  deriving BEq, Repr

structure GroupMember where
  person : String
  recordedAsParticipant : Evidence := .unknown
  choice : MemberChoice := .unknown
  deriving Repr

inductive HeldRight where
  | alone | shared (roster : List GroupMember) (rosterComplete : Evidence) (coversEntireRight : Evidence)
  | unknown | disputed
  deriving Repr

private def notListed (complete : Evidence) (label : String) : Guard :=
  let refs := [entiretySource, remainingSource]
  .all [.deny (fact "Das Rollenverzeichnis aller rechtlich Mitberechtigten ist vollständig" complete refs),
    fact label .unknown refs]

private def HeldRight.exerciseGuard (h : HeldRight) (actingHolder : String) : Guard :=
  let refs := [entiretySource, remainingSource]
  match h with
  | .alone => .top
  | .shared entries complete whole =>
    let people := entries.map (·.person)
    let listedActing := (entries.filter fun e => e.person == actingHolder).map fun e =>
      fact s!"{e.person} ist der mitausübende erklärende Berechtigte" (match e.choice with
        | .joined => .yes | .rightExpired | .didNotExercise => .no | .unknown => .unknown | .disputed => .disputed) refs
    let joined := if listedActing.isEmpty then notListed complete "Die erklärende Person kann dem unvollständig erfassten Kreis angehören"
      else Guard.any listedActing
    .all [.check "Gemeinschaftliche Berechtigte sind verschieden und konkret bezeichnet"
        (decide people.Nodup && people.all (!·.isEmpty)),
      fact "Gemeinschaftliches Recht war mehreren Personen zugeordnet"
        (if 2 ≤ entries.length then .yes else if complete == .yes then .no else .unknown) refs,
      fact "Alle rechtlich mitberechtigten Personen sind im Rollenverzeichnis erfasst"
        (match complete with | .no => .unknown | other => other) refs,
      fact "Ausübung erstreckt sich auf das ganze Vorkaufsrecht" whole refs,
      joined,
      Guard.all (entries.map fun e => .all [
        fact s!"{e.person} ist dem gemeinschaftlichen Recht zugeordnet" e.recordedAsParticipant refs,
        fact s!"Die Rechtsstellung und Ausübungsentscheidung von {e.person} sind bekannt" (match e.choice with
          | .unknown => .unknown | .disputed => .disputed | _ => .yes) refs])]
  | .unknown => fact "Alleinige oder gemeinschaftliche Berechtigung und notwendige Mitwirkung" .unknown refs
  | .disputed => fact "Berechtigtenkreis für diese Ausübung streitig" .disputed refs

structure Exercise where
  sale : String
  right : String
  fromHolder : String
  toObligated : String
  received : Observation := .unknown
  legallyEffectiveDeclarationApartFromPurchaseForm : Evidence := .unknown
  jointlyHeld : HeldRight := .unknown
  deriving Repr

structure PurchaseCase where
  sale : Sale
  terms : Terms
  notices : NoticeDossier
  exercise : Exercise
  ownershipClaimId : String := ""
  deriving Repr

def PurchaseCase.exerciseGuard (s : Scope) (p : PurchaseCase) : Guard :=
  let f := p.sale
  let e := p.exercise
  let refs := [contractReferenceSource, purchaseSource, exerciseSource]
  let endOfPeriod := match e.received.when? with
    | some actual => p.notices.expiredBy s f actual
    | none => fact "Zeitlicher Bezug der Ausübung zur Mitteilung und zum Fristende" .unknown [periodsSource]
  .all [f.base s refs, f.covered s, .deny f.processBar, .deny f.inheritanceException, p.terms.side.assessment.permissible,
    .check "Erklärung bezieht sich auf Vorkaufsrecht und Drittkauf und richtet sich an den Verpflichteten"
      (e.sale == f.id && e.right == s.right && e.fromHolder == s.holder && e.toObligated == f.seller),
    e.received.seen s.asOf "Zugang der Vorkaufserklärung" refs,
    ordered f.concluded e.received false refs,
    fact "Die Erklärung erfüllt die sonstigen Voraussetzungen der Vorkaufsausübung einschließlich Zugang"
      e.legallyEffectiveDeclarationApartFromPurchaseForm [exerciseSource, formSource],
    e.jointlyHeld.exerciseGuard e.fromHolder, .deny endOfPeriod]

def exerciseRules (s : Scope) (p : PurchaseCase) : List (Branch String) :=
  let f := p.sale
  let g := p.exerciseGuard s
  let holders := match p.exercise.jointlyHeld with
    | .shared entries complete _ =>
      let nonParticipants := entries.map fun e =>
        fact s!"{e.person} übt nicht aus oder das Vorkaufsrecht ist für diese Person erloschen" (match e.choice with
          | .didNotExercise | .rightExpired => .yes | .joined => .no | .unknown => .unknown | .disputed => .disputed)
          [remainingSource]
      Guard.any (nonParticipants ++ [notListed complete "Es kann weitere Mitberechtigte geben, die nicht ausüben"])
    | .alone => .bottom
    | .unknown => fact "Ausübung durch verbleibende Mitberechtigte" .unknown [remainingSource]
    | .disputed => fact "Ausübung durch verbleibende Mitberechtigte ist streitig" .disputed [remainingSource]
  let whole := match p.exercise.jointlyHeld with
    | .shared .. => p.exercise.jointlyHeld.exerciseGuard p.exercise.fromHolder
    | .alone => .bottom
    | .unknown => fact "Gemeinschaftliche Ausübung ist zu prüfen" .unknown [entiretySource]
    | .disputed => fact "Gemeinschaftliche Ausübung ist streitig" .disputed [entiretySource]
  [branch s "464-exercise-declared-to-obligor" [exerciseSource, formSource]
      "Der Berechtigte hat das Recht durch die rechtlich hinreichende Erklärung gegenüber dem Verpflichteten ausgeübt. Die Form des Drittkaufs ist für diese Erklärung nicht erforderlich."
      g p.exercise.received f.id,
   branch s "464-new-purchase-on-original-terms" [contractSource]
      s!"Ein Kauf zwischen {s.holder} und {f.seller} entsteht unter den Bedingungen des Drittkaufs, soweit sie der Vorkauf gesetzlich erfasst."
      g p.exercise.received f.id,
   branch s "472-shared-right-exercised-as-a-whole" [entiretySource]
      "Die gemeinschaftlich Berechtigten erfassen mit ihrer Ausübung das ganze Vorkaufsrecht."
      (.all [g, whole]) p.exercise.received f.id,
   branch s "472-remaining-holders-exercise-as-a-whole" [remainingSource]
      "Die verbleibenden Berechtigten können das ganze Vorkaufsrecht ausüben."
      (.all [g, holders]) p.exercise.received f.id]

inductive AgreementPosition where
  | allowed | excluded | noAgreement | unknown | disputed
  deriving Repr

inductive Entity where
  | person | juridicalPerson | legallyCapablePartnership | unknown | disputed
  deriving Repr

def Entity.inSpecialRegime : Entity → Evidence
  | .juridicalPerson | .legallyCapablePartnership => .yes
  | .person => .no | .unknown => .unknown | .disputed => .disputed

structure TransferSetting where
  holderEntity : Entity
  transferAgreement : AgreementPosition
  inheritanceAgreement : AgreementPosition
  limitedDuration : Evidence := .unknown
  interpretationRemainsInDoubt : Evidence := .unknown
  qualifyingCorporateSuccession : Evidence := .unknown
  deriving Repr

def transferRules (s : Scope) (t : TransferSetting) : List (Branch String) :=
  let refs := [personalTransferSource]
  let alive := s.beforeEvent (.occurred s.asOf) "Bestand des konkret bezeichneten dinglichen Vorkaufsrechts" refs
  let ownership := match s.basis with
    | .personal => .bottom
    | .ownershipOfOtherParcel d _ => .check "Das Vorkaufsrecht ist mit einem anderen Grundstück verbunden" (d.id != s.land.id)
    | .unknown => fact "Ein Unterfall der grundstücksbezogenen Berechtigung ist belegt" .unknown [inseparableSource]
    | .disputed => fact "Grundstücksbezogene Berechtigung ist streitig" .disputed [inseparableSource]
  let personal := match s.basis with
    | .personal => .top
    | .ownershipOfOtherParcel .. => .bottom
    | .unknown => fact "Subjektiv-persönliche Bestellung ist offen" .unknown [personalSeparateSource]
    | .disputed => fact "Subjektiv-persönliche Bestellung ist streitig" .disputed [personalSeparateSource]
  let noTransferTerm := fact "Übertragbarkeit ist nicht rechtsgeschäftlich vereinbart" (match t.transferAgreement with
    | .noAgreement => .yes | .allowed | .excluded => .no | .unknown => .unknown | .disputed => .disputed) refs
  let allowed (agreement : AgreementPosition) := fact "Anderweitige Vereinbarung gestattet den Rechtsübergang"
    (match agreement with | .allowed => .yes | .noAgreement | .excluded => .no
                          | .unknown => .unknown | .disputed => .disputed) refs
  let corporate := Guard.all [personal, noTransferTerm,
    fact "Recht steht einer juristischen Person oder rechtsfähigen Personengesellschaft zu"
      t.holderEntity.inSpecialRegime [corporateSource]]
  let doubt := Guard.all [personal,
    fact "Inhalt des Rechts bestimmt seine Vererblichkeit nicht wirksam anders" (match t.inheritanceAgreement with
      | .noAgreement => .yes | .allowed | .excluded => .no | .unknown => .unknown | .disputed => .disputed) [limitedTimeSource],
    fact "Das Vorkaufsrecht ist auf eine bestimmte Zeit beschränkt" t.limitedDuration [limitedTimeSource],
    fact "Der Vertragsinhalt über die Vererblichkeit bleibt nach Auslegung zweifelhaft"
      t.interpretationRemainsInDoubt [limitedTimeSource]]
  [branch s "1103-appurtenant-right-remains-with-property" [inseparableSource]
      "Das zugunsten des jeweiligen Eigentümers bestellte Vorkaufsrecht bleibt mit dem Eigentum am herrschenden Grundstück verbunden."
      (.all [alive, ownership]),
   branch s "1103-personal-right-cannot-be-attached-to-land" [personalSeparateSource]
      "Das einer bestimmten Person zustehende Recht kann nicht mit dem Eigentum an einem Grundstück verbunden werden."
      (.all [alive, personal]),
   branch s "473-personal-right-default-intransferable" refs
      "Das persönlich eingeräumte Vorkaufsrecht ist im geprüften Ausschnitt unübertragbar."
      (.all [alive, personal, .deny (allowed t.transferAgreement), .deny corporate]),
   branch s "473-personal-right-default-not-inherited" refs
      "Das persönlich eingeräumte Vorkaufsrecht geht im geprüften Ausschnitt nicht auf Erben über."
      (.all [alive, personal, .deny (allowed t.inheritanceAgreement), .deny doubt]),
   branch s "473-agreed-transfer-exception" refs
      "Die wirksame Bestimmung gestattet die Übertragung des persönlich eingeräumten Vorkaufsrechts."
      (.all [alive, personal, allowed t.transferAgreement]),
   branch s "473-agreed-inheritance-exception" refs
      "Die wirksame Bestimmung lässt das persönlich eingeräumte Vorkaufsrecht auf den Erben übergehen."
      (.all [alive, personal, allowed t.inheritanceAgreement]),
   branch s "473-fixed-term-presumed-inheritable" [limitedTimeSource]
      "Das auf bestimmte Zeit beschränkte Recht ist nach der Zweifelsregel vererblich."
      (.all [alive, doubt]),
   branch s "1098-corporate-transfer-analogy" [corporateSource]
      "Für die Übertragung dieses persönlichen Vorkaufsrechts gelten §§ 1059a–1059d entsprechend."
      (.all [alive, corporate]),
   branch s "1098-corporate-transfer-established" [corporateSource]
      "Der bezeichnete Unternehmens- oder Rechtsnachfolgeübergang genügt den entsprechend einschlägigen Voraussetzungen des § 1059a."
      (.all [alive, corporate, fact "Der konkrete Rechtsübergang ist im entsprechenden Sonderregime rechtlich festgestellt"
        t.qualifyingCorporateSuccession [corporateSource]])]

structure ThirdDisposal where
  disposition : PriorityNotice.LaterDisposition
  protectedClaim : PriorityNotice.Claim
  affectedPart : PriorityNotice.AffectedPart
  sameBurdenedExtent : Evidence := .unknown
  deriving Repr

private def PurchaseCase.matchesTitleClaim (s : Scope) (p : PurchaseCase) (c : PriorityNotice.Claim) : Guard :=
  .check "Der gesicherte Anspruch ist der konkret bezeichnete Eigentumsverschaffungsanspruch aus diesem Vorkauf"
    (!p.ownershipClaimId.isEmpty && c.id == p.ownershipClaimId && c.originalCreditor == s.holder &&
      c.debtor == p.sale.seller && c.target.parcelId == s.land.id && c.direction == .grant)

private def ThirdDisposal.relative (s : Scope) (p : PurchaseCase) (d : ThirdDisposal) : Guard :=
  let refs := [noticeEffectSource, PriorityNotice.relativeSource]
  let time := s.asOf.tick?
  let noticeEpoch := s.registeredAt.when?.bind Moment.tick?
  .all [p.exerciseGuard s, d.protectedClaim.suitable,
    p.matchesTitleClaim s d.protectedClaim,
    .check "Betroffener Teil ist genau dieser Verfügung und diesem Anspruch zugeordnet"
      (!d.affectedPart.id.isEmpty && d.affectedPart.claim == d.protectedClaim.id && d.affectedPart.disposition == d.disposition.id),
    (match time, noticeEpoch with
      | some observed, some registered => .all [d.disposition.inScope d.protectedClaim observed noticeEffectSource,
          if registered == d.disposition.observation.atTime then fact "Vorrangfolge gleich erfasster Grundbuchakte ist offen" .unknown refs
          else .check "Drittverfügung folgt der Eintragung des dinglichen Vorkaufsrechts"
            (registered < d.disposition.observation.atTime)]
      | _, _ => fact "Zeitlicher Nachrang gegenüber der Registrierung dieses Rechts" .unknown refs),
    fact "Dispositionsgegenstand und beeinträchtigender Anteil entsprechen dem geschützten Belastungsumfang"
      d.sameBurdenedExtent refs,
    .deny (fact "Dem Vorgang kommt eine speziell rechtlich belegte frühere Erwerbsposition zugute"
      d.disposition.priorityFromEarlierPosition refs),
    fact "Die konkrete Verfügung vereitelt oder beeinträchtigt den geschützten Anspruch in diesem Teil"
      d.affectedPart.relation.classified refs]

def thirdPartyRules (s : Scope) (p : PurchaseCase) (d : ThirdDisposal)
    (a : PriorityNotice.LaterAcquisition) (c : PriorityNotice.ConsentDemand) : List (Branch String) :=
  let refs := [noticeEffectSource, PriorityNotice.relativeSource]
  let g := d.relative s p
  let claimTime := p.exercise.received.when?.bind Moment.tick?
  let operative := claimTime.map (max d.disposition.observation.atTime)
  let consent := match s.asOf.tick? with
    | some t => c.requirements d.protectedClaim d.disposition a s.holder d.affectedPart.id t PriorityNotice.consentSource
    | none => fact "Zeitbezug des Anspruchs auf Zustimmung ist gesondert festzustellen" .unknown [PriorityNotice.consentSource]
  [branch s "1098-claim-has-priority-notice-effect" [noticeEffectSource]
      "Der Eigentumsverschaffungsanspruch aus der Ausübung ist Dritten gegenüber wie durch eine Vormerkung gesichert."
      (.all [p.exerciseGuard s, p.matchesTitleClaim s d.protectedClaim]) p.exercise.received d.protectedClaim.id,
   ⟨"1098-relative-ineffectiveness", refs, d.disposition.id,
    s!"Die spätere Verfügung ist gegenüber {s.holder} im beeinträchtigenden Teil {d.affectedPart.id} unwirksam.",
    g, operative⟩,
   branch s "1098-883-expanded-disposition-modes" [noticeEffectSource, PriorityNotice.expandedSource]
      "Die relative Wirkung erfasst im belegten Ausschnitt auch Vollstreckung, Arrest oder eine Verfügung durch den Insolvenzverwalter."
      (.all [g, fact "Verfügung erfolgt auf dem erweiterten gesetzlichen Weg" d.disposition.mode.extended refs])
      (subject := d.disposition.id),
   branch s "1098-888-consent-from-identified-acquirer" [noticeEffectSource, PriorityNotice.consentSource]
      s!"{s.holder} kann vom konkret bezeichneten Erwerber {a.acquirer} die Zustimmung zur {c.action.description} verlangen."
      (.all [g, consent]) (subject := a.id)]

structure AncillaryNoticeEffect where
  claim : PriorityNotice.Claim
  heir : String
  heirOfObligatedAndLimitationRelevant : Evidence := .unknown
  relativeHeirRuleApplies : Evidence := .unknown
  rankedAcquisition : Evidence := .unknown
  newRightScopeSecured : Evidence := .unknown
  rankRuleAppliesByAnalogy : Evidence := .unknown
  deriving Repr

def otherPriorityEffects (s : Scope) (p : PurchaseCase) (f : AncillaryNoticeEffect) : List (Branch String) :=
  let refs := [noticeEffectSource]
  let base := Guard.all [p.exerciseGuard s, f.claim.suitable, p.matchesTitleClaim s f.claim]
  [branch s "1098-883-rank-of-secured-acquisition" [noticeEffectSource, PriorityNotice.rankSource]
      "Für die so gesicherte dingliche Einräumung richtet sich der Rang nach der Eintragung des dinglichen Vorkaufsrechts."
      (.all [base, fact "Recht ist im bezeichneten Umfang durch Einräumung erworben" f.rankedAcquisition refs,
        fact "Erworbener Umfang fällt unter die konkret gesicherte Rechtsposition" f.newRightScopeSecured refs,
        fact "Rangfolge ist für diesen Einräumungsvorgang entsprechend rechtlich einschlägig" f.rankRuleAppliesByAnalogy refs])
      s.registeredAt f.claim.id,
   branch s "1098-884-heir-cannot-invoke-limited-liability" [noticeEffectSource, PriorityNotice.heirSource]
      "Im rechtlich gesicherten Umfang kann sich der bezeichnete Erbe des Verpflichteten nicht auf die relevante Haftungsbeschränkung berufen."
      (.all [base, .check "Erbe ist von der Person des Verpflichteten verschieden und bezeichnet" (!f.heir.isEmpty && f.heir != p.sale.seller),
        fact "Erbenstellung und konkrete Haftungsbegrenzung betreffen gerade diesen Verpflichteten und Anspruch"
          f.heirOfObligatedAndLimitationRelevant refs,
        fact "Die entsprechende Wirkung von § 884 wird für dieses Verhältnis rechtlich angewandt" f.relativeHeirRuleApplies refs])
      (subject := f.heir)]

inductive OutcomeKind where
  | exercised | expired | otherwiseLegallyExcluded | unknown | disputed
  deriving Repr

structure OutcomeNotification where
  owner : NewOwner
  outcome : OutcomeKind
  dispositionKnownBy : Observation := .unknown
  exclusionFromSeparateGround : Evidence := .unknown
  told : Observation := .unknown
  informedBy : String := ""
  informedTo : String := ""
  concernsActualOutcome : Evidence := .unknown
  timely : Evidence := .unknown
  deriving Repr

def notifyNewOwnerRules (s : Scope) (p : PurchaseCase) (n : OutcomeNotification) : List (Branch String) :=
  let refs := [reportOutcomeSource]
  let f := p.sale
  let outcome := match n.outcome with
    | .exercised => .all [p.exerciseGuard s, ordered p.exercise.received n.dispositionKnownBy false refs]
    | .expired => match n.dispositionKnownBy.when? with
      | some atTime => .all [p.notices.expiredBy s f atTime, .deny (p.exerciseGuard s)]
      | none => fact "Zeitpunkt des abschließenden rechtlichen Fristbefunds" .unknown refs
    | .otherwiseLegallyExcluded => .all [.deny (p.exerciseGuard s),
        fact "Ausübung ist aus einem gesondert rechtlich festgestellten Grund ausgeschlossen"
          n.exclusionFromSeparateGround refs]
    | .unknown => fact "Ausübung oder endgültiger Ausschluss ist zu klären" .unknown refs
    | .disputed => fact "Ausübung oder Ausschluss ist im geprüften Zeitraum streitig" .disputed refs
  let initiation := match n.dispositionKnownBy, n.owner.acquired with
    | .occurred known, .occurred owner => Observation.occurred (if known.noLaterThan owner then owner else known)
    | .disputed, _ | _, .disputed => .disputed
    | _, _ => .unknown
  let gate := Guard.all [f.base s refs, f.covered s, n.owner.guard s f s.asOf refs, outcome,
    n.owner.tenureAt initiation s.asOf refs,
    n.dispositionKnownBy.seen s.asOf "Ausübung oder festgestellter Ausschluss des Vorkaufsrechts" refs]
  [branch s "1099-obligated-must-notify-new-owner" refs
      s!"{f.seller} hat den neuen Eigentümer {n.owner.person} über die erfolgte oder ausgeschlossene Ausübung zu benachrichtigen."
      gate initiation n.owner.id,
   branch s "1099-outcome-notification-performed" refs
      "Die Mitteilung über den festgestellten Ausgang ging dem neuen Eigentümer rechtzeitig zu."
      (.all [gate, n.told.seen s.asOf "Neuer Eigentümer wurde tatsächlich benachrichtigt" refs,
        ordered initiation n.told false refs,
        n.owner.tenureAt n.told s.asOf refs,
        .check "Diese Benachrichtigung wurde vom Verpflichteten an den rechtlich zugeordneten neuen Eigentümer erteilt"
          (n.informedBy == f.seller && n.informedTo == n.owner.person),
        fact "Mitteilung betrifft den festgestellten Ausgang dieses konkreten Vorkaufs"
          n.concernsActualOutcome refs,
        fact "Mitteilung ist nach dem gesetzlichen Maßstab sobald erfolgt" n.timely refs]) n.told n.owner.id]

structure PriceLedger where
  sale : String
  buyer : String
  firstPriceCent : Nat
  firstPriceSettledCent : Nat
  legallySettledAndMeasured : Evidence := .unknown
  owedPreemptionPriceCent : Option Nat := none
  actualPreemptionPriceEstablished : Evidence := .unknown
  deriving Repr

private def PriceLedger.guard (p : PriceLedger) (f : Sale) (refs : List String) : Guard := .all [
  .check "Beträge beziehen sich auf den bezeichneten Drittkauf und dessen Käufer"
    (p.sale == f.id && p.buyer == f.buyer && 0 < p.firstPriceCent && p.firstPriceSettledCent ≤ p.firstPriceCent),
  fact "Vertragspreis und rechtlich bereits berichtigter Anteil sind im geprüften Umfang ordnungsgemäß festgestellt"
    p.legallySettledAndMeasured refs]

structure Reimbursement where
  payee : String
  byHolder : String
  purchase : String
  performed : Observation := .unknown
  actualSettledCent : Option Nat := none
  recognizesThisReimbursement : Evidence := .unknown
  deriving Repr

structure PreemptorTitle where
  id : String
  registeredParty : String
  land : String
  whereFromSale : String
  acquired : Observation := .unknown
  ownershipAndRegistrationProved : Evidence := .unknown
  previousOwnerLostBecauseOfPreemption : Evidence := .unknown
  deriving Repr

structure BuyerConsequences where
  previousAcquisition : NewOwner
  price : PriceLedger
  settlement : Reimbursement
  preemptorAcquisition : PreemptorTitle
  previousOwnerHasPropertyForSurrender : Evidence := .unknown
  buyerSideStillOwnsAtAssessment : Evidence := .unknown
  buyerSideOwnedImmediatelyBeforePreemptorTitle : Evidence := .unknown
  deriving Repr

private def NewOwner.buyerSide (o : NewOwner) (f : Sale) (refs : List String) : Guard :=
  match o.route with
  | .buyer => .check "Der neue Eigentümer ist der vertraglich bezeichnete Käufer" (o.person == f.buyer)
  | .successorOfBuyer succeeded => .all [.check "Rechtsnachfolger ist vom ursprünglichen Käufer verschieden"
      (o.person != f.buyer), fact "Rechtsnachfolge gerade des bezeichneten Käufers ist belegt" succeeded refs]
  | .anotherThirdParty => .bottom
  | .unknown => fact "Neuer Eigentümer ist Käufer oder dessen Rechtsnachfolger" .unknown refs
  | .disputed => fact "Zuordnung zur Käuferseite ist streitig" .disputed refs

def buyerRules (s : Scope) (p : PurchaseCase) (b : BuyerConsequences) : List (Branch String) :=
  let refs := [retainConsentSource, retainDeliverySource, recoverPriceSource]
  let f := p.sale
  let old := b.previousAcquisition
  let new := b.preemptorAcquisition
  let base := Guard.all [p.exerciseGuard s, old.guard s f s.asOf refs, old.buyerSide f refs, b.price.guard f refs]
  let paid := Guard.check "Der ursprüngliche Kaufpreis ist in einem positiven Umfang berichtigt" (0 < b.price.firstPriceSettledCent)
  let reimbursed := Guard.all [
    .check "Erstattung stammt vom Berechtigten und betrifft gerade den dafür legitimierten Erwerber und denselben Kauf"
      (b.settlement.payee == old.person && b.settlement.byHolder == s.holder && b.settlement.purchase == f.id),
    ordered f.concluded b.settlement.performed false refs,
    b.settlement.performed.seen s.asOf "Rechtlich einschlägige Kaufpreiserstattung ist tatsächlich geleistet" refs,
    fact "Die Erstattung wird auf genau diesen Kaufpreisersatz angerechnet" b.settlement.recognizesThisReimbursement refs,
    match b.settlement.actualSettledCent with
    | some cents => .check "Die anrechenbare Erstattung deckt den zu erstattenden Betrag vollständig"
        (b.price.firstPriceSettledCent ≤ cents)
    | none => fact "Anrechenbarer Erstattungsbetrag ist ungeklärt" .unknown refs]
  let acquired := Guard.all [base,
    .check "Das durch ausgeübten Vorkauf begründete Eigentum bezieht sich auf dasselbe Grundstück und genau den Berechtigten"
      (!new.id.isEmpty && new.registeredParty == s.holder && new.land == s.land.id && new.whereFromSale == f.id),
    new.acquired.seen s.asOf "Berechtigter ist als Eigentümer eingetragen und erwirbt dieses Grundstück" refs,
    ordered old.acquired new.acquired true refs,
    ordered p.exercise.received new.acquired false refs,
    fact "Eintragung und Eigentumserwerb des Berechtigten sind rechtlich festgestellt"
      new.ownershipAndRegistrationProved refs,
    fact "Die bezeichnete Käuferseite hielt das Eigentum unmittelbar vor dem Eigentumserwerb des Vorkaufsberechtigten"
      b.buyerSideOwnedImmediatelyBeforePreemptorTitle refs]
  let originalTitleLost := Guard.all [acquired,
    fact "Eigentum des Käufers oder Rechtsnachfolgers ging infolge dieser Geltendmachung verloren"
      new.previousOwnerLostBecauseOfPreemption [releaseBuyerSource]]
  let currentBuyerTitle := Guard.all [
    fact "Neuer Eigentümer der Käuferseite ist im Bewertungszeitpunkt noch als Eigentümer legitimiert"
      b.buyerSideStillOwnsAtAssessment [retainConsentSource],
    if acquired.established then fact "Widersprechende Eigentumsbelege zum Bewertungszeitpunkt" .disputed [retainConsentSource]
    else .top]
  let reimbursementBasis := Guard.any [currentBuyerTitle, acquired]
  let releaseAmount := match b.price.owedPreemptionPriceCent with
    | some cents => s!"{s.holder} wird im Überschneidungsumfang von {min cents b.price.firstPriceSettledCent} Cent von der aus dem Vorkauf geschuldeten Kaufpreiszahlung frei."
    | none => "Die Befreiung richtet sich nach dem betragsmäßig zuzuordnenden Erstattungsumfang."
  [branch s "1100-buyer-side-may-withhold-registration-consent" [retainConsentSource]
      "Der neue Eigentümer der Käuferseite kann die Zustimmung zur Eintragung des Berechtigten bis zur vollständigen Erstattung des berichtigten Kaufpreisteils verweigern."
      (.all [base, paid, .deny reimbursed, currentBuyerTitle]) (subject := old.id),
   branch s "1100-buyer-side-may-withhold-surrender" [retainDeliverySource]
      "Die Käuferseite kann die Herausgabe bis zur vollständigen Erstattung des berichtigten Kaufpreisteils verweigern."
      (.all [base, paid, .deny reimbursed, reimbursementBasis,
        fact "Die Käuferseite hat das Grundstück zur Herausgabe noch in ihrer Hand"
          b.previousOwnerHasPropertyForSurrender [retainDeliverySource]]) (subject := old.id),
   branch s "1100-prior-owner-demands-reimbursement-against-surrender" [recoverPriceSource]
      "Der bisherige Eigentümer kann den noch nicht erstatteten berichtigten Kaufpreisteil gegen Herausgabe des Grundstücks verlangen."
      (.all [acquired, paid, .deny reimbursed,
        fact "Der bisherige Eigentümer hat gerade dieses Grundstück noch zur Herausgabe inne"
          b.previousOwnerHasPropertyForSurrender [recoverPriceSource]]) new.acquired old.id,
   branch s "1101-releases-corresponding-preemption-price" [releaseBeneficiarySource]
      releaseAmount (.all [base, paid, reimbursementBasis,
        fact "Der aus dem Vorkauf geschuldete Vergleichsbetrag ist rechtlich bestimmt"
          b.price.actualPreemptionPriceEstablished [releaseBeneficiarySource],
        match b.price.owedPreemptionPriceCent with
        | some cents => .check "Erstattungsbetrag überschneidet sich positiv mit dem Vorkaufspreis" (0 < cents)
        | none => fact "Höhe der aus dem Vorkauf geschuldeten Kaufpreisforderung" .unknown [releaseBeneficiarySource]])
      (subject := f.id),
   branch s "1102-buyer-released-unpaid-price" [releaseBuyerSource]
      s!"Der Käufer wird von seiner noch nicht berichtigten Kaufpreisschuld von {b.price.firstPriceCent - b.price.firstPriceSettledCent} Cent frei."
      (.all [originalTitleLost, .check "Ein Teil des Käuferpreises ist noch offen" (b.price.firstPriceSettledCent < b.price.firstPriceCent)])
      new.acquired f.id,
   branch s "1102-buyer-no-recovery-paid-price" [paidPriceFinalSource]
      s!"Der Käufer kann aus diesem Eigentumsverlust den bereits berichtigten Teil von {b.price.firstPriceSettledCent} Cent nicht zurückfordern."
      (.all [originalTitleLost, paid]) new.acquired f.id]

inductive PaymentSchedule where
  | noFixedTime | fixed (boundary : Deadline) (legallyApplicable : Evidence) | unknown | disputed
  deriving Repr

structure ExclusionCase where
  right : String
  affectedParcel : String
  holderUnknown : Evidence := .unknown
  lastRelatedEntry : Observation := .unknown
  lastEntryConcernsThisRight : Evidence := .unknown
  mayNeedPaymentBoundary : PaymentSchedule := .unknown
  legalStart : Observation := .unknown
  tenorWindow : Deadline := .unknown
  lengthLegallyEstablished : Evidence := .unknown
  ownerAcknowledgedUnder212 : Evidence := .unknown
  finalExclusionOrder : Observation := .unknown
  orderLawfulAndFinal : Evidence := .unknown
  deriving Repr

def exclusionRules (s : Scope) (e : ExclusionCase) : List (Branch String) :=
  let refs := [exclusionSource]
  let kind := match s.basis with
    | .personal => .yes | .ownershipOfOtherParcel .. => .no | .unknown => .unknown | .disputed => .disputed
  let identity := Guard.all [s.identity refs,
    .check "Aufgebot betrifft dieses Grundstück und das bezeichnete dingliche Vorkaufsrecht"
      (e.right == s.right && e.affectedParcel == s.land.id),
    fact "Bestelltes dingliches Vorkaufsrecht steht im betrachteten Ausgangszustand fest"
      s.constitutionLegallyEstablished refs]
  let entriesConsistent : Guard := match s.registeredAt, e.lastRelatedEntry with
    | .occurred first, .occurred last =>
      if first.noLaterThan last then .top
      else fact "Letzte einschlägige Eintragung soll vor der nachgewiesenen Eintragung desselben Rechts liegen" .disputed refs
    | .disputed, _ =>
      fact "Die bereits bekannte Registereintragung für dasselbe Recht ist streitig" .disputed refs
    | .absent, .occurred _ =>
      fact "Ausdrücklich verneinte und positiv behauptete Registereintragung desselben Rechts widersprechen einander" .disputed refs
    | _, _ => .top
  let window := Guard.all [e.lastRelatedEntry.seen s.asOf "Letzte dieses Vorkaufsrecht betreffende Eintragung" refs,
    entriesConsistent,
    fact "Es handelt sich um die letzte auf dieses Vorkaufsrecht bezogene Eintragung" e.lastEntryConcernsThisRight refs,
    ordered e.lastRelatedEntry e.legalStart false refs,
    (match e.mayNeedPaymentBoundary with
      | .noFixedTime => .top
      | .fixed boundary relevant => .all [fact "Kalendermäßiger Zahlungszeitpunkt ist entsprechend maßgeblich"
          relevant refs, ordered boundary.observation e.legalStart false refs]
      | .unknown => fact "Maßgeblichkeit einer kalendermäßig bestimmten Zahlungszeit" .unknown refs
      | .disputed => fact "Entsprechende Berücksichtigung der Zahlungszeit ist streitig" .disputed refs),
    e.legalStart.seen s.asOf "Rechtlich festgestellter Beginn der entsprechend anzuwendenden Frist" refs,
    ordered e.legalStart e.tenorWindow.observation true refs,
    fact "Zehnjahresfrist nach den entsprechend angewandten Voraussetzungen des § 1170 ist rechtlich bestimmt"
      e.lengthLegallyEstablished refs,
    e.tenorWindow.elapsed s.asOf refs,
    .deny (fact "Der Eigentümer hat das Vorkaufsrecht innerhalb der maßgeblichen Frist in einer nach § 212 Absatz 1 Nummer 1 geeigneten Weise anerkannt"
      e.ownerAcknowledgedUnder212 refs)]
  let allowed := Guard.all [identity, fact "Vorkaufsrecht ist subjektiv-persönlich bestellt" kind refs,
    fact "Der Berechtigte ist im maßgeblichen Aufgebotsverfahren unbekannt" e.holderUnknown refs, window]
  [branch s "1104-unknown-holder-may-be-excluded" refs
      "Das subjektiv-persönliche Recht des unbekannten Berechtigten kann im geprüften Aufgebotsverfahren ausgeschlossen werden."
      allowed (subject := e.right),
   branch s "1104-right-extinguished-after-final-order" [extinctionSource]
      "Das Vorkaufsrecht erlischt mit der Rechtskraft des konkret zugeordneten Ausschließungsbeschlusses."
      (.all [allowed, ordered e.tenorWindow.observation e.finalExclusionOrder false refs,
        e.finalExclusionOrder.seen s.asOf "Rechtskraft des Ausschließungsbeschlusses" [extinctionSource],
        fact "Der Ausschließungsbeschluss ist für gerade dieses Recht rechtskräftig und wirksam"
          e.orderLawfulAndFinal [extinctionSource]]) e.finalExclusionOrder e.right,
   branch s "1104-appurtenant-right-outside-exclusion" [noAppurtenantExclusionSource]
      "Das zugunsten des jeweiligen Eigentümers bestellte Vorkaufsrecht fällt außerhalb dieses Ausschlussverfahrens."
      (.all [identity, .deny (fact "Vorkaufsrecht ist subjektiv-persönlich bestellt" kind refs)]) (subject := e.right)]

private def has (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.supported

private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && !b.supported && !(b.guard.established false)

private def onDay (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month date, 0⟩

private def in2026 (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Observation :=
  .occurred (onDay 2026 month date)

private def tick (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Tick :=
  (onDay 2026 month date).tick?.getD 0

private def estate : Scope :=
  ⟨"Vorkaufsrecht R", ⟨"Grundstück W", .land⟩, .wholeParcel, "Vera", .personal, "Samuel", in2026 1 5,
    .yes, .yes, .yes, onDay 2026 6 15, .initialOwnerOrHeirs⟩
private def dominant : Scope := { estate with basis := .ownershipOfOtherParcel ⟨"Grundstück U", .land⟩ .yes }
private def encumberedShare : Scope := { estate with burden := .share "Miteigentumsanteil W2" .yes }
private def sale : Sale := {
  id := "Drittkauf K"
  land := estate.land.id
  seller := estate.originalOwner
  buyer := "Kim"
  representedOwnerAtSale := estate.originalOwner
  concluded := in2026 2 10
  substantivelyQualifiesAsPurchase := .yes
  sellerIsObligatedOwnerOrRepresentative := .yes
  withinBurdenedExtent := .yes
  ownerIsOriginalOwnersHeir := .no
  noPriorExhaustingSale := .yes
  kind := .ordinary
  buyerStatutoryHeirOfSeller := .no
  madeInViewOfFutureInheritance := .no
  heirSaleConstruction := .doubtAfterInterpretation }
private def heirSale : Sale := { sale with seller := "Erbin Elsa", representedOwnerAtSale := "Erbin Elsa", ownerIsOriginalOwnersHeir := .yes }
private def insolvencySale : Sale := { sale with seller := "Insolvenzverwalter Ivan", kind := .insolvency .yes }
private def equipment : AccessorySale := ⟨"Zugeordnete Maschine", estate.land.id, sale.id, .yes, .yes, .doubtAfterInterpretation⟩
private def ancillary : Terms := { side := .none }
private def irreplaceable : Terms := { ancillary with side := .required .no .notAssessable .no }
private def monetized : Terms := { ancillary with side := .required .no (.assessed 12000) .no }
private def mainPackage : TotalPrice := ⟨12000000, 2, 3, .yes, ["Zubehör Z"], .yes⟩
private def deferment : Deferral := ⟨3000000, 1000000, .yes, .no, .no, .no⟩

private def berlinHolidays : Deadlines.Holidays := [
  ⟨(onDay 2026 4 13).day, "Berlin", .no⟩,
  ⟨(onDay 2026 5 20).day, "Berlin", .no⟩]
private def noticesCalendar : NoticePeriod := .statutory (.declaration (some "Berlin")) berlinHolidays
private def first : SaleNotice := ⟨"Mitteilung M", sale.id, sale.buyer, estate.holder, in2026 2 12, .buyer, .yes, .yes, .unknown⟩
private def receivedOwner : NewOwner := ⟨"Eigentum N", sale.buyer, estate.land.id, sale.id,
  in2026 3 5, .yes, .buyer, .continuesThrough (onDay 2026 5 1)⟩
private def ownerMessage : SaleNotice := ⟨"Neue Mitteilung N", sale.id, receivedOwner.person, estate.holder,
  in2026 3 20, .newOwner receivedOwner, .yes, .no, .atReceipt⟩
private def distinctOwnerMessage (tenure : OwnershipTenure) : SaleNotice :=
  let title := { receivedOwner with
    person := "Ida"
    route := .anotherThirdParty
    tenure := tenure }
  { ownerMessage with sentBy := title.person, senderRole := .newOwner title }
private def noticeHistory : NoticeDossier := ⟨[first, ownerMessage], .yes, noticesCalendar⟩
private def declaration : Exercise := ⟨sale.id, estate.right, estate.holder, sale.seller, in2026 4 13, .yes, .alone⟩
private def regular : PurchaseCase := ⟨sale, ancillary, noticeHistory, declaration, "Eigentumsverschaffungsanspruch C"⟩
private def late : PurchaseCase := { regular with exercise := { declaration with received := in2026 4 14 } }
private def beforeNotice : PurchaseCase := { regular with exercise := { declaration with received := in2026 2 11 } }
private def noNotice : PurchaseCase := { regular with notices := ⟨[], .yes, noticesCalendar⟩ }
private def jointly : Exercise := { declaration with jointlyHeld := .shared [
  ⟨estate.holder, .yes, .joined⟩, ⟨"Mitberechtigter Justus", .yes, .didNotExercise⟩] .yes .yes }
private def wrongMember : Exercise :=
  let members : List GroupMember := [⟨"Clara", .yes, .joined⟩, ⟨"Justus", .yes, .didNotExercise⟩]
  { jointly with jointlyHeld := .shared members .yes .yes }
private def incompleteRoster : Exercise :=
  let members : List GroupMember := [⟨"Clara", .yes, .joined⟩, ⟨"Justus", .yes, .didNotExercise⟩]
  { jointly with jointlyHeld := .shared members .no .yes }
private def partialDeclaration : Exercise :=
  let members : List GroupMember := [⟨estate.holder, .yes, .joined⟩, ⟨"Justus", .yes, .joined⟩]
  { jointly with jointlyHeld := .shared members .yes .no }
private def openJoint : Exercise :=
  let members : List GroupMember := [⟨estate.holder, .yes, .joined⟩, ⟨"Justus", .yes, .unknown⟩]
  { jointly with jointlyHeld := .shared members .yes .yes }
private def independentDeadline : NoticePeriod :=
  .specificallyDeterminedWithoutReceipt (.known (onDay 2026 4 12).day) .yes
private def ineffectiveDeadline : NoticePeriod :=
  .specificallyDeterminedWithoutReceipt (.known (onDay 2026 7 1).day) .no
    (some (.declaration (some "Berlin"), berlinHolidays))
private def laterNoticeDeadline : NoticePeriod :=
  .specificallyDetermined (.known (onDay 2026 5 21).day) ownerMessage.id .yes
private def insolvencyPurchase : PurchaseCase := { noNotice with
  sale := insolvencySale
  exercise := { declaration with toObligated := insolvencySale.seller } }

private def transferBasic : TransferSetting := ⟨.person, .noAgreement, .noAgreement, .no, .no, .no⟩
private def agreedTransfer : TransferSetting := { transferBasic with transferAgreement := .allowed, inheritanceAgreement := .allowed }
private def corporate : TransferSetting := { transferBasic with holderEntity := .legallyCapablePartnership, qualifyingCorporateSuccession := .yes }
private def termInheritance : TransferSetting := { transferBasic with limitedDuration := .yes, interpretationRemainsInDoubt := .yes }
private def outcomeReport : OutcomeNotification := ⟨receivedOwner, .exercised, in2026 4 13, .no,
  in2026 4 14, sale.seller, receivedOwner.person, .yes, .yes⟩
private def notificationAfterTitleLost : OutcomeNotification := { outcomeReport with
  owner := { receivedOwner with tenure := .lostAt (onDay 2026 4 15) }
  told := in2026 4 17 }

private def claim : PriorityNotice.Claim := ⟨regular.ownershipClaimId, estate.holder, sale.seller,
  .parcel estate.land.id, "Eigentum W für Vera", .grant, .future, .yes, .yes⟩
private def disposition : PriorityNotice.LaterDisposition := ⟨"Verfügung D", ⟨"Grundbucheintragung zugunsten Kim", tick 3 5, .yes⟩,
  .parcel estate.land.id, .transaction, sale.seller, .yes, .no⟩
private def relative : ThirdDisposal := ⟨disposition, claim, ⟨"Erfasster Umfang W", claim.id, disposition.id, .defeats⟩, .yes⟩
private def thirdParty : PriorityNotice.LaterAcquisition := ⟨"Dritterwerb E", disposition.id, sale.buyer,
  .registeredRight "Eigentum des Kim", ⟨"Erwerb nach Verfügung", tick 3 5, .yes⟩, .yes⟩
private def consent : PriorityNotice.ConsentDemand := ⟨estate.holder, sale.buyer, claim.id, thirdParty.id,
  relative.affectedPart.id, .entry "Eigentum für Vera", .yes, .yes, .yes⟩
private def estateEffect : AncillaryNoticeEffect := ⟨claim, "Rechtsnachfolger Roman", .yes, .yes, .yes, .yes, .yes⟩

private def price : PriceLedger := ⟨sale.id, sale.buyer, 25000000, 5000000, .yes, some 25000000, .yes⟩
private def unsettled : Reimbursement := ⟨sale.buyer, estate.holder, sale.id, .absent, some 0, .no⟩
private def entered : PreemptorTitle := ⟨"Eintragung B", estate.holder, estate.land.id, sale.id,
  in2026 5 4, .yes, .yes⟩
private def unentered : PreemptorTitle := { entered with
  acquired := .absent
  ownershipAndRegistrationProved := .no
  previousOwnerLostBecauseOfPreemption := .no }
private def stillBuyer : BuyerConsequences := ⟨receivedOwner, price, unsettled, unentered, .yes, .yes, .no⟩
private def becamePreemptor : BuyerConsequences := { stillBuyer with
  preemptorAcquisition := entered
  buyerSideStillOwnsAtAssessment := .no
  buyerSideOwnedImmediatelyBeforePreemptorTitle := .yes }
private def alreadyReimbursed : BuyerConsequences := { stillBuyer with
  settlement := ⟨sale.buyer, estate.holder, sale.id, in2026 4 17, some 5000000, .yes⟩ }

private def oldDate : Moment := onDay 2014 1 5
private def oldEstate : Scope := { estate with
  holder := "Unbekannter Berechtigter"
  holderEntitled := .unknown
  registeredAt := .occurred oldDate }
private def exclusion : ExclusionCase := ⟨oldEstate.right, oldEstate.land.id, .yes, .occurred oldDate, .yes,
  .noFixedTime, .occurred oldDate, .known (onDay 2024 1 6).day, .yes, .no,
  .occurred (onDay 2025 2 1), .yes⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem landShareAccessoryAndSaleExtentChecked :
    has (constitutionRules estate) "1094-dingliche-encumbrance-eligible" = true ∧
    has (constitutionRules dominant) "1094-dominant-parcel-eligible" = true ∧
    has (constitutionRules encumberedShare) "1095-legal-co-ownership-share-can-be-encumbered" = true ∧
    has (constitutionRules { estate with burden := .parcelArea }) "1094-dingliche-encumbrance-eligible" = false ∧
    has (accessoryRules estate sale equipment) "1096-include-accessory-in-doubt" = true ∧
    has (accessoryRules estate sale { equipment with actuallySoldWithLand := .no }) "1096-accessory-within-scope" = false ∧
    has (saleRules estate heirSale) "1097-sale-within-agreed-range" = true ∧
    has (saleRules estate { sale with noPriorExhaustingSale := .no }) "1097-sale-within-agreed-range" = false ∧
    has (saleRules { estate with saleCases := .everySale } { sale with noPriorExhaustingSale := .no })
      "1097-sale-within-agreed-range" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem realPreemptionDistinguishesSaleProcessAndHeirPurpose :
    has (saleRules estate insolvencySale) "1098-freehand-insolvency-sale-exception" = true ∧
    has (saleRules estate insolvencySale) "471-execution-or-insolvency-bars-exercise" = false ∧
    has (saleRules estate { sale with kind := .insolvency .no }) "471-execution-or-insolvency-bars-exercise" = true ∧
    has (saleRules estate { sale with kind := .compulsoryExecution }) "471-execution-or-insolvency-bars-exercise" = true ∧
    has (saleRules estate { sale with buyerStatutoryHeirOfSeller := .yes, madeInViewOfFutureInheritance := .yes })
      "470-excluded-heir-sale" = true ∧
    has (saleRules estate { sale with buyerStatutoryHeirOfSeller := .yes, madeInViewOfFutureInheritance := .no })
      "470-excluded-heir-sale" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem ancillaryPriceAndDeferredPriceConsequencesChecked :
    has (termRules estate sale { ancillary with conditionOnNonExercise := .yes }) "465-condition-ineffective-against-preemptor" = true ∧
    has (termRules estate sale monetized) "466-monetary-substitute-for-side-performance" = true ∧
    has (termRules estate sale irreplaceable) "466-unassessable-essential-side-performance-bars-exercise" = true ∧
    has (termRules estate sale { ancillary with side := .required .no .notAssessable .yes })
      "466-unassessable-immaterial-side-performance-omitted" = true ∧
    has (termRules estate sale { ancillary with totalPrice := some mainPackage }) "467-proportional-price" = true ∧
    has (termRules estate sale { ancillary with totalPrice := some mainPackage }) "467-seller-can-demand-extension" = true ∧
    has (termRules estate sale { ancillary with deferral := some deferment }) "468-deferral-requires-security" = true ∧
    has (termRules estate sale { ancillary with deferral := some { deferment with assumedMortgageDebtForThisPart := .yes } })
      "468-deferral-with-mortgage-without-security" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem receiptDeadlineAndTimeOfExerciseChecked :
    has (exerciseRules estate regular) "464-new-purchase-on-original-terms" = true ∧
    has (exerciseRules estate late) "464-new-purchase-on-original-terms" = false ∧
    has (exerciseRules estate { late with notices := { noticeHistory with entries := [ownerMessage] } })
      "464-new-purchase-on-original-terms" = true ∧
    has (exerciseRules estate beforeNotice) "464-new-purchase-on-original-terms" = true ∧
    has (exerciseRules estate noNotice) "464-new-purchase-on-original-terms" = true ∧
    openBy (exerciseRules estate { noNotice with notices := { noNotice.notices with period := .unknown } })
      "464-new-purchase-on-original-terms" = true ∧
    has (exerciseRules estate { noNotice with notices := { noNotice.notices with period := independentDeadline } })
      "464-new-purchase-on-original-terms" = false ∧
    has (exerciseRules estate { late with notices := { noticeHistory with period := ineffectiveDeadline } })
      "464-new-purchase-on-original-terms" = false ∧
    openBy (exerciseRules estate { late with notices := { noticeHistory with period := laterNoticeDeadline } })
      "464-new-purchase-on-original-terms" = true ∧
    has (exerciseRules estate { regular with exercise := { declaration with toObligated := sale.buyer } })
      "464-new-purchase-on-original-terms" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem remainingMembersAndCorporateRegimeDoNotCollapse :
    has (exerciseRules estate { regular with exercise := jointly }) "472-remaining-holders-exercise-as-a-whole" = true ∧
    has (exerciseRules estate { regular with exercise := wrongMember })
      "472-remaining-holders-exercise-as-a-whole" = false ∧
    openBy (exerciseRules estate { regular with exercise := incompleteRoster })
      "472-remaining-holders-exercise-as-a-whole" = true ∧
    openBy (exerciseRules estate { regular with exercise := openJoint })
      "472-remaining-holders-exercise-as-a-whole" = true ∧
    has (transferRules estate transferBasic) "473-personal-right-default-intransferable" = true ∧
    has (transferRules estate agreedTransfer) "473-agreed-transfer-exception" = true ∧
    has (transferRules estate agreedTransfer) "473-agreed-inheritance-exception" = true ∧
    has (transferRules estate agreedTransfer) "473-personal-right-default-not-inherited" = false ∧
    has (transferRules estate corporate) "473-personal-right-default-intransferable" = false ∧
    has (transferRules estate corporate) "1098-corporate-transfer-established" = true ∧
    has (transferRules dominant corporate) "1098-corporate-transfer-analogy" = false ∧
    has (transferRules dominant corporate) "1103-appurtenant-right-remains-with-property" = true ∧
    has (transferRules estate termInheritance) "473-fixed-term-presumed-inheritable" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem protectedClaimsAgreeOnExtentAndActualPurchaser :
    has (thirdPartyRules estate regular relative thirdParty consent) "1098-relative-ineffectiveness" = true ∧
    has (thirdPartyRules estate regular relative thirdParty consent) "1098-888-consent-from-identified-acquirer" = true ∧
    has (thirdPartyRules estate late relative thirdParty consent) "1098-relative-ineffectiveness" = false ∧
    has (thirdPartyRules estate regular { relative with protectedClaim := { claim with id := "Unabhängiger Anspruch" } }
      thirdParty consent) "1098-relative-ineffectiveness" = false ∧
    has (thirdPartyRules estate regular relative thirdParty { consent with against := "Unbeteiligter" })
      "1098-888-consent-from-identified-acquirer" = false ∧
    has (thirdPartyRules estate regular { relative with disposition := { disposition with mode := .execution } }
      thirdParty consent) "1098-883-expanded-disposition-modes" = true ∧
    has (otherPriorityEffects estate regular estateEffect) "1098-883-rank-of-secured-acquisition" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem purchaserWithholdingAndPriceDischargeHaveDifferentTriggers :
    has (notifyNewOwnerRules estate regular outcomeReport) "1099-outcome-notification-performed" = true ∧
    has (buyerRules estate regular stillBuyer) "1100-buyer-side-may-withhold-registration-consent" = true ∧
    has (buyerRules estate regular alreadyReimbursed) "1100-buyer-side-may-withhold-registration-consent" = false ∧
    has (buyerRules estate regular stillBuyer) "1101-releases-corresponding-preemption-price" = true ∧
    has (buyerRules estate regular { stillBuyer with buyerSideStillOwnsAtAssessment := .no })
      "1101-releases-corresponding-preemption-price" = false ∧
    has (buyerRules estate regular stillBuyer) "1102-buyer-released-unpaid-price" = false ∧
    has (buyerRules estate regular becamePreemptor) "1100-prior-owner-demands-reimbursement-against-surrender" = true ∧
    has (buyerRules estate regular { becamePreemptor with buyerSideOwnedImmediatelyBeforePreemptorTitle := .no })
      "1100-prior-owner-demands-reimbursement-against-surrender" = false ∧
    has (buyerRules estate regular becamePreemptor) "1102-buyer-released-unpaid-price" = true ∧
    has (buyerRules estate regular becamePreemptor) "1102-buyer-no-recovery-paid-price" = true ∧
    has (buyerRules estate regular { becamePreemptor with
      previousAcquisition := { receivedOwner with route := .anotherThirdParty } }) "1102-buyer-released-unpaid-price" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem notificationsRequireAnOwnerAtTheRelevantEvent :
    has (noticeRules estate sale { noticeHistory with entries := [ownerMessage] })
      "469-effective-contract-notice" = true ∧
    openBy (noticeRules estate sale { noticeHistory with entries := [distinctOwnerMessage .unknown] })
      "469-effective-contract-notice" = true ∧
    has (noticeRules estate sale { noticeHistory with entries := [distinctOwnerMessage (.lostAt (onDay 2026 3 15))] })
      "469-effective-contract-notice" = false ∧
    openBy (noticeRules estate sale { noticeHistory with entries := [{ ownerMessage with authorityTime := .unknown }] })
      "469-effective-contract-notice" = true ∧
    has (noticeRules estate sale { noticeHistory with entries := [
      { distinctOwnerMessage (.lostAt (onDay 2026 3 15)) with
        authorityTime := .atLegallyAssignedEvent (onDay 2026 3 12) .yes }] })
      "469-effective-contract-notice" = true ∧
    has (noticeRules estate sale { noticeHistory with entries := [first] })
      "469-effective-contract-notice" = true ∧
    has (notifyNewOwnerRules estate regular notificationAfterTitleLost)
      "1099-obligated-must-notify-new-owner" = true ∧
    has (notifyNewOwnerRules estate regular notificationAfterTitleLost)
      "1099-outcome-notification-performed" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem exclusionRequiresUnknownPersonalHolderAndFinalOrder :
    has (exclusionRules oldEstate exclusion) "1104-right-extinguished-after-final-order" = true ∧
    has (exclusionRules oldEstate { exclusion with finalExclusionOrder := .absent }) "1104-right-extinguished-after-final-order" = false ∧
    has (exclusionRules oldEstate { exclusion with ownerAcknowledgedUnder212 := .yes }) "1104-unknown-holder-may-be-excluded" = false ∧
    openBy (exclusionRules { oldEstate with registeredAt := .occurred (onDay 2020 1 5) } exclusion)
      "1104-right-extinguished-after-final-order" = true ∧
    has (exclusionRules { oldEstate with registeredAt := .unknown } exclusion)
      "1104-right-extinguished-after-final-order" = true ∧
    has (exclusionRules { oldEstate with basis := dominant.basis } exclusion) "1104-appurtenant-right-outside-exclusion" = true ∧
    has (exclusionRules { oldEstate with basis := dominant.basis } exclusion) "1104-right-extinguished-after-final-order" = false := by decide

private def demo (id description : String) (s : Scope) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  { id, description, findings, asOf := s.asOf.tick?, issues }

def package : Package where
  id := "real-right-of-preemption"
  title := "Dingliches Vorkaufsrecht nach §§ 1094–1104 BGB"
  cases := [
    demo "VP-1094-PERSONAL" "Das Grundstück W ist Gegenstand eines persönlich eingeräumten dinglichen Vorkaufsrechts." estate
      (constitutionRules estate),
    demo "VP-1094-APPURTENANT" "Das Recht wird zugunsten des jeweiligen Eigentümers eines anderen Grundstücks bestellt." dominant
      (constitutionRules dominant),
    demo "VP-1095-CO-OWNER-SHARE" "Der geprüfte Bruchteil ist ein bestimmter Anteil eines Miteigentümers." encumberedShare
      (constitutionRules encumberedShare),
    demo "VP-1095-PHYSICAL-AREA" "Geprüft wird eine faktische Grundstücksteilfläche ohne eigenständigen Miteigentumsanteil." { estate with burden := .parcelArea }
      (constitutionRules { estate with burden := .parcelArea }),
    demo "VP-1096-ACCESSORY-IN-DOUBT" "Die Anlage ist Zubehör und wird gemeinsam mit dem Grundstück verkauft. Ein Auslegungszweifel über ihre Einbeziehung bleibt." estate
      (accessoryRules estate sale equipment),
    demo "VP-1096-NOT-SOLD-WITH-LAND" "Die im Rechtssinn zugeordnete Zubehörsache wird nicht mit dem Grundstück verkauft." estate
      (accessoryRules estate sale { equipment with actuallySoldWithLand := .no }),
    demo "VP-1096-EXPLICIT-SCOPE" "Das Vertragswerk bezieht das konkret zugeordnete mitverkaufte Zubehör ausdrücklich ein." estate
      (accessoryRules estate sale { equipment with intention := .included }),
    demo "VP-1097-ORIGINAL-OWNER-HEIR" "Die Erbin des Eigentümers bei Bestellung verkauft das Grundstück im erstmaligen erfassten Verkaufsfall." estate
      (saleRules estate heirSale),
    demo "VP-1097-EXHAUSTED-FIRST-SALE" "Ein früherer erfasster Verkauf hat das auf einen Verkaufsfall beschränkte Recht bereits verbraucht." estate
      (saleRules estate { sale with noPriorExhaustingSale := .no }),
    demo "VP-1097-ALL-SALES" "Das Recht ist für alle Verkaufsfälle bestellt. Es hat bereits einen früheren erfassten Verkauf gegeben." { estate with saleCases := .everySale }
      (saleRules { estate with saleCases := .everySale } { sale with noPriorExhaustingSale := .no }),
    demo "VP-1097-SELECTED-SALES-OPEN" "Das Recht umfasst mehrere ausgewählte Verkaufsfälle. Ob der konkrete Verkauf dazugehört, bleibt offen." { estate with saleCases := .specifiedMultiple .unknown }
      (saleRules { estate with saleCases := .specifiedMultiple .unknown } sale),
    demo "VP-1098-INSOLVENCY-FREEHAND" "Ivan verkauft das Grundstück als Insolvenzverwalter aus freier Hand. Der bestellungsbezogene Eigentümer bleibt dem Vorgang zugeordnet." estate
      (saleRules estate insolvencySale ++ exerciseRules estate insolvencyPurchase),
    demo "VP-1098-INSOLVENCY-OTHER" "Verkauf aus der Insolvenzmasse, der nicht aus freier Hand durch den Insolvenzverwalter vorgenommen wird." estate
      (saleRules estate { sale with kind := .insolvency .no }),
    demo "VP-471-EXECUTION" "Der als Anlass geprüfte Eigentumsverkauf erfolgte im Wege der Zwangsvollstreckung." estate
      (saleRules estate { sale with kind := .compulsoryExecution } ++
        exerciseRules estate { regular with sale := { sale with kind := .compulsoryExecution } }),
    demo "VP-470-IN-VIEW-OF-INHERITANCE" "Der Käufer ist gesetzlicher Erbe und der Verkauf erfolgte im Hinblick darauf. Der Inhalt des Vorkaufsrechts bleibt diesbezüglich auslegungszweifelhaft." estate
      (saleRules estate { sale with buyerStatutoryHeirOfSeller := .yes, madeInViewOfFutureInheritance := .yes }),
    demo "VP-470-HEIR-WITHOUT-FUTURE-INHERITANCE-PURPOSE" "Der Käufer ist gesetzlicher Erbe, doch ein Bezug des konkreten Verkaufs auf das künftige Erbrecht wird verneint." estate
      (saleRules estate { sale with buyerStatutoryHeirOfSeller := .yes, madeInViewOfFutureInheritance := .no }),
    demo "VP-463-NO-QUALIFYING-PURCHASE" "Der geprüfte Vorgang ist als Schenkung eingeordnet. Ein einschlägiger Drittkauf ist verneint." estate
      (saleRules estate { sale with substantivelyQualifiesAsPurchase := .no }),
    demo "VP-464-REGULAR-EXERCISE" "Die Erklärung geht dem Verpflichteten am letzten zulässigen Tag zu. Der Drittkauf trägt den gesonderten Vorkauf." estate
      (exerciseRules estate regular),
    demo "VP-464-WRONG-RECIPIENT" "Die Erklärung über die Ausübung geht lediglich dem Drittkäufer zu." estate
      (exerciseRules estate { regular with exercise := { declaration with toObligated := sale.buyer } }),
    demo "VP-464-AFTER-FIRST-DEADLINE" "Zwei Mitteilungen sind wirksam. Die Erklärung geht erst nach der durch die frühere Mitteilung ausgelösten Grenze zu." estate
      (noticeRules estate sale noticeHistory ++ exerciseRules estate late),
    demo "VP-464-BEFORE-NOTICE" "Der wirksame Drittkauf steht fest. Der Berechtigte übt das Recht vor dem Empfang der ersten wirksamen Mitteilung aus." estate
      (exerciseRules estate beforeNotice),
    demo "VP-465-BUYER-CLAUSES" "Der Drittkauf enthält sowohl die Bedingung fehlender Ausübung als auch einen Rücktrittsvorbehalt für den Fall der Ausübung." estate
      (termRules estate sale { ancillary with conditionOnNonExercise := .yes, rescissionReservedForExercise := .yes }),
    demo "VP-466-SIDE-PERFORMANCE-VALUE" "Vera kann die vereinbarte Nebenleistung nicht selbst bewirken. Ihr Geldwert ist mit 120 Euro rechtlich bestimmt." estate
      (termRules estate sale monetized ++ exerciseRules estate { regular with terms := monetized }),
    demo "VP-466-ESSENTIAL-UNASSESSABLE" "Unmögliche und nicht schätzbare Nebenleistung ist für den Drittkauf entscheidend." estate
      (termRules estate sale irreplaceable ++ exerciseRules estate { regular with terms := irreplaceable }),
    demo "VP-466-UNNECESSARY-UNASSESSABLE" "Der Drittkauf wäre auch ohne die unersetzbare Nebenleistung erfolgt." estate
      (termRules estate sale { ancillary with side := .required .no .notAssessable .yes } ++
        exerciseRules estate { regular with terms := { ancillary with side := .required .no .notAssessable .yes } }),
    demo "VP-467-PROPORTIONATE-AND-INSEPARABLE" "Ein zugeordneter Gesamtpreis betrifft mehrere Gegenstände. Genau zwei von drei vergleichbaren Werteinheiten entfallen auf den Vorkauf. Trennung eines weiteren Stücks wäre nachteilig." estate
      (termRules estate sale { ancillary with totalPrice := some mainPackage }),
    demo "VP-468-SECURITY-REQUIRED" "Für den bezeichneten Kaufpreisteil ist die Stundung vereinbart. Geeignete Sicherheit und Hypothekenausnahme fehlen." estate
      (termRules estate sale { ancillary with deferral := some deferment }),
    demo "VP-468-SECURITY-FURNISHED" "Geeignete Sicherheit wurde für den geprüften gestundeten Kaufpreisanteil erbracht." estate
      (termRules estate sale { ancillary with deferral := some { deferment with securityActuallyGivenAndSufficient := .yes } }),
    demo "VP-468-MORTGAGE-EXCEPTIONS" "Ein Stundungsanteil ist durch die vereinbarte neue Hypothek gesichert. Für einen zweiten Fall ist die in Anrechnung übernommene bereits gesicherte Schuld belegt." estate
      (termRules estate sale { ancillary with deferral := some { deferment with mortgageOnLandAgreedForThisPart := .yes } } ++
        termRules estate sale { ancillary with deferral := some { deferment with assumedMortgageDebtForThisPart := .yes } }),
    demo "VP-469-BUYER-MAY-NOTIFY" "Die erste ausreichende Mitteilung kommt vom Drittkäufer, ihre rechtzeitige Erteilung ist belegt." estate
      (noticeRules estate sale { noticeHistory with entries := [first] }),
    demo "VP-469-AGREED-INDEPENDENT-BOUNDARY" "Wirksam bestimmtes Fristende unabhängig von bereits empfangener Mitteilung. Die exklusive Grenze ist vor dem Empfang der Ausübungserklärung erreicht." estate
      (noticeRules estate sale { noNotice.notices with period := independentDeadline } ++
        exerciseRules estate { noNotice with notices := { noNotice.notices with period := independentDeadline } }),
    demo "VP-469-INEFFECTIVE-AGREEMENT-STATUTORY-BACKUP" "Die abweichende Frist wurde ausdrücklich als unwirksam beurteilt. Die gesetzlichen Kalenderbelege sind vorhanden und die Ausübung erfolgte erst nach Fristablauf." estate
      (noticeRules estate sale { noticeHistory with period := ineffectiveDeadline } ++
        exerciseRules estate { late with notices := { noticeHistory with period := ineffectiveDeadline } }),
    demo "VP-469-EARLIER-NOTICE-THAN-NAMED-START" "Für die abweichende Frist liegt ein Bezug zu einer Mitteilung vor. Für eine andere, frühere zugegangene Mitteilung bleibt die Auswirkung offen." estate
      (noticeRules estate sale { noticeHistory with period := laterNoticeDeadline } ++
        exerciseRules estate { late with notices := { noticeHistory with period := laterNoticeDeadline } }),
    demo "VP-469-NOTICE-BOUNDARY-OPEN" "Mitteilungen sind erfasst. Ob und wie eine gesetzliche oder festgelegte Ausübungsfrist abläuft, kann nicht abschließend festgestellt werden." estate
      (noticeRules estate sale { noticeHistory with period := .unknown } ++
        exerciseRules estate { regular with notices := { noticeHistory with period := .unknown } }),
    demo "VP-472-REMAINING-MEMBERS" "Eine Mitberechtigte übt aus. Der zweite Mitberechtigte hat ausdrücklich von der Ausübung abgesehen. Die Erklärung erfasst das Vorkaufsrecht ganz." estate
      (exerciseRules estate { regular with exercise := jointly }),
    demo "VP-472-PARTIAL-EXERCISE" "Beide Mitberechtigten versuchen, das gemeinschaftliche Vorkaufsrecht nur teilweise auszuüben." estate
      (exerciseRules estate { regular with exercise := partialDeclaration }),
    demo "VP-472-PARTICIPANT-DECISION-OPEN" "Die Ausübungsentscheidung einer mitberechtigten Person ist unbekannt." estate
      (exerciseRules estate { regular with exercise := openJoint }),
    demo "VP-472-INCOMPLETE-ROSTER-DECLARANT" "Die erklärende Person fehlt in der ausdrücklich unvollständigen Liste der Mitberechtigten." estate
      (exerciseRules estate { regular with exercise := incompleteRoster }),
    demo "VP-473-DEFAULT-INTRANSFERABLE" "Ein subjektiv-persönliches Recht einer natürlichen Person enthält keine abweichende Regelung von Übertragbarkeit oder Vererblichkeit." estate
      (transferRules estate transferBasic),
    demo "VP-473-AGREED-EXCEPTIONS" "Der Inhalt des persönlichen Vorkaufsrechts lässt Übertragung und Vererbung jeweils ausdrücklich zu." estate
      (transferRules estate agreedTransfer),
    demo "VP-473-TIME-LIMITED-INHERITANCE" "Das Recht ist auf bestimmte Zeit beschränkt. Der Vertragsinhalt über seine Vererblichkeit bleibt im Zweifel." estate
      (transferRules estate termInheritance),
    demo "VP-1098-CORPORATE-TRANSFER" "Eine rechtsfähige Personengesellschaft ist persönlich berechtigt. Übertragbarkeit ist nicht vereinbart. Die entsprechende Prüfung des konkret bezeichneten Übergangs ist belegt." estate
      (transferRules estate corporate),
    demo "VP-1098-III-APPURTENANT" "Die Gesellschaft ist als Eigentümerin des herrschenden Grundstücks berechtigt. Der Anspruch auf selbstständige Übertragung wird geprüft." dominant
      (transferRules dominant corporate),
    demo "VP-1098-RELATIVE-USE-AND-CONSENT" "Nach Eintragung des dinglichen Vorkaufsrechts wird Eigentum an den Drittkäufer übertragen. Vorkauf und Anspruch sind konkret festgestellt. Seine Eintragungszustimmung ist für diesen Anspruch notwendig." estate
      (thirdPartyRules estate regular relative thirdParty consent),
    demo "VP-1098-RELATIVE-PART-OPEN" "Dritterwerb und Vorkauf sind belegt. Ob derselbe Erwerb den geschützten Anteil beeinträchtigt, ist offen." estate
      (thirdPartyRules estate regular { relative with affectedPart := { relative.affectedPart with relation := .unknown } }
        thirdParty consent),
    demo "VP-1098-LATER-EXECUTION" "Der aus einem regulären Kauf entstandene Vorkaufsanspruch ist im Rang gesichert. Erst die separat geprüfte spätere andere Verfügung erfolgte im Wege der Zwangsvollstreckung." estate
      (thirdPartyRules estate regular { relative with disposition := { disposition with mode := .execution } } thirdParty consent),
    demo "VP-1098-SUPPLEMENTARY-EFFECTS" "Rang und Umfang des dinglich gesicherten Anspruchs und eine entsprechende Wirkung gegenüber dem Erben des Verpflichteten sind individuell belegt." estate
      (otherPriorityEffects estate regular estateEffect),
    demo "VP-1099-NEW-OWNER-NOTIFIES" "Der zwischenzeitlich eingetragene neue Eigentümer teilt dem Berechtigten den Vertragsinhalt mit." estate
      (noticeRules estate sale { noticeHistory with entries := [ownerMessage] }),
    demo "VP-1099-SENDING-OWNER-TITLE-OPEN" "Ida erwarb das Grundstück früher. Ob ihr Eigentum beim Empfang ihrer Mitteilung noch bestand, ist unbekannt." estate
      (noticeRules estate sale { noticeHistory with entries := [distinctOwnerMessage .unknown] }),
    demo "VP-1099-FORMER-OWNER-NOTICE" "Ida erwarb das Grundstück früher und verlor es belegbar vor dem Empfang ihrer Mitteilung. Ida war weder Verpflichtete noch Drittkäuferin." estate
      (noticeRules estate sale { noticeHistory with entries := [distinctOwnerMessage (.lostAt (onDay 2026 3 15))] }),
    demo "VP-1099-UNDETERMINED-OWNERSHIP-TIME" "Empfang und Eigentumserwerb sind belegt. Welcher Zeitpunkt vor oder bei Zugang für die Mitteilungsbefugnis maßgeblich ist, bleibt ungeklärt." estate
      (noticeRules estate sale { noticeHistory with entries := [{ ownerMessage with authorityTime := .unknown }] }),
    demo "VP-1099-SUCCESSOR-NOTIFIED-OF-EXERCISE" "Der Berechtigte hat das Recht wirksam ausgeübt. Der Verpflichtete benachrichtigt zeitnah den inzwischen eingetragenen Eigentümer." estate
      (notifyNewOwnerRules estate regular outcomeReport),
    demo "VP-1099-NOTIFICATION-RECEIVED-AFTER-OWNERSHIP-LOSS" "Der Verpflichtete übersendet dem Eigentümer die Nachricht über die Ausübung. Vor dem Zugang verliert der Empfänger das Eigentum." estate
      (notifyNewOwnerRules estate regular notificationAfterTitleLost),
    demo "VP-1099-EXPIRED-NOTIFY-OWNER" "Bei Ablauf der durch die Mitteilung bestimmten Frist war keine Ausübung erfolgt. Der Verpflichtete teilt dem neuen Eigentümer den festgestellten Ausschluss mit." estate
      (notifyNewOwnerRules estate { regular with exercise := { declaration with received := .absent } }
        { outcomeReport with outcome := .expired, dispositionKnownBy := in2026 4 14, told := in2026 4 15 }),
    demo "VP-1100-CONSENT-AND-DELIVERY-WITHHELD" "Vom ersten Kaufpreis sind 50.000 Euro bezahlt. Der Käufer ist Eigentümer. Erstattung ist noch nicht erfolgt und Grundstücksübergabe wie Eintragungszustimmung stehen aus." estate
      (buyerRules estate regular stillBuyer),
    demo "VP-1100-REIMBURSEMENT-ALREADY-PAID" "Der bereits berichtigte Kaufpreisteil ist vollständig erstattet. Die Zurückbehaltungsrechte wegen dieses Betrags werden geprüft." estate
      (buyerRules estate regular alreadyReimbursed),
    demo "VP-1100-REIMBURSEMENT-AGAINST-SURRENDER" "Die Vorkaufsberechtigte wird als neue Eigentümerin eingetragen. Der bisherige Käufer besitzt das Grundstück noch und verlangt Erstattung gegen Herausgabe." estate
      (buyerRules estate regular becamePreemptor),
    demo "VP-1100-OTHER-OWNER" "Der neue Eigentümer ist weder der Käufer noch dessen Rechtsnachfolger." estate
      (buyerRules estate regular { stillBuyer with previousAcquisition :=
        { receivedOwner with person := "Andere Eigentümerin", route := .anotherThirdParty } }),
    demo "VP-1101-OVERLAPPING-AMOUNTS" "Ein aus dem Vorkauf geschuldeter Betrag überschneidet sich mit der Erstattungspflicht gegenüber der Käuferseite. Die tatsächliche Erstattung ist noch offen." estate
      (buyerRules estate regular { stillBuyer with settlement := { unsettled with performed := .unknown } }),
    demo "VP-1101-FORMER-BUYER-NO-AFFILIATED-TRANSFER" "Die Käuferseite war Eigentümerin, hat das Grundstück aber anderweitig verloren. Der Vorkaufsberechtigte ist bisher nicht eingetragen." estate
      (buyerRules estate regular { stillBuyer with buyerSideStillOwnsAtAssessment := .no }),
    demo "VP-1102-LOSS-AND-SETTLEMENT" "Der Käufer verliert sein Eigentum durch die Geltendmachung des Vorkaufsrechts. Der ursprüngliche Kaufpreis ist erst teilweise berichtigt." estate
      (buyerRules estate regular becamePreemptor),
    demo "VP-1102-BUYER-SUCCESSOR-LOSES" "Ein rechtlich festgestellter Rechtsnachfolger des Käufers verliert das Grundstück durch die wirksame Geltendmachung. Der unter dem ersten Vertrag verpflichtete Käufer schuldet noch einen Teil des Kaufpreises." estate
      (buyerRules estate regular { becamePreemptor with previousAcquisition :=
        { receivedOwner with person := "Ralf", route := .successorOfBuyer .yes } }),
    demo "VP-1103-APPURTENANT" "Die Berechtigung folgt dem Eigentum am herrschenden Grundstück. Eine losgelöste Verfügung wird geprüft." dominant
      (transferRules dominant transferBasic),
    demo "VP-1103-PERSONAL" "Eine bestimmte Person ist berechtigt. Es wird geprüft, ob das Recht an ihr Grundstück gebunden werden kann." estate
      (transferRules estate transferBasic),
    demo "VP-1104-FINAL-EXCLUSION" "Ein persönlich Berechtigter ist unbekannt. Die entsprechende Zehnjahresfrist ist ohne berücksichtigungsfähiges Anerkenntnis verstrichen und der Ausschließungsbeschluss rechtskräftig." oldEstate
      (exclusionRules oldEstate exclusion),
    demo "VP-1104-ACKNOWLEDGMENT" "Ein rechtswirksames Anerkenntnis innerhalb der einschlägigen Zehnjahresfrist steht fest." oldEstate
      (exclusionRules oldEstate { exclusion with ownerAcknowledgedUnder212 := .yes }),
    demo "VP-1104-LAST-REGISTRY-ENTRY-BEFORE-CONSTITUTION" "Die als letzte bezeichnete Eintragung liegt vor der nachgewiesenen Registrierung desselben Rechts." { oldEstate with registeredAt := .occurred (onDay 2020 1 5) }
      (exclusionRules { oldEstate with registeredAt := .occurred (onDay 2020 1 5) } exclusion),
    demo "VP-1104-BOUND-TO-DOMINANT-LAND" "Die Berechtigung steht dem jeweiligen Eigentümer des herrschenden Grundstücks zu." { oldEstate with basis := dominant.basis }
      (exclusionRules { oldEstate with basis := dominant.basis } exclusion)]

end GermanLegalLean.BGB.RealRightOfPreemption
