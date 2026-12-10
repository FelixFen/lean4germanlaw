import GermanLegalLean.Statutes.BGB.PostDivorceNeed

namespace GermanLegalLean.BGB.PostDivorceCapacity

open FamilySupport
open PostDivorceCare (Review)
open PostDivorceNeed (AmountContext AssetHolding)

abbrev capacitySource := "bgb.1581.1.1.equitable-liability-when-full-support-endangers-obligors-adequate-maintenance"
abbrev principalSource := "bgb.1581.1.2.obligor-need-not-realize-principal-if-uneconomic-or-inequitable"

structure DebtorAsset where
  context : AmountContext
  debtor : String
  property : String
  position : String
  specificallyPartOfDebtorsPrincipal : Evidence := .unknown
  legallyAvailableCents : Nat
  holding : AssetHolding := .unknown
  deriving Repr

def DebtorAsset.scope (a : DebtorAsset) (r : Review) : Guard :=
  if !a.context.equalsCase r || a.debtor != r.key.debtor then
    gap principalSource "Der konkret zugeordnete Vermögensstamm gehört zum Unterhaltsverpflichteten dieses Zeitraums"
  else .all [r.scope principalSource,
    (if a.property.isEmpty || a.position.isEmpty then gap principalSource "Der konkrete abgrenzbare Teil des Vermögensstamms ist bezeichnet" else .top),
    fact principalSource "Der konkret bezeichnete Wert gehört zum Vermögensstamm der unterhaltsverpflichteten Person"
      a.specificallyPartOfDebtorsPrincipal]

def DebtorAsset.excused (a : DebtorAsset) (r : Review) : Guard := .all [a.scope r,
  match a.holding with
  | .requiresRealization _ unequal examined unfair => .any [
    fact principalSource "Die konkret bewertete Verwertung dieses Vermögensstamms wäre unwirtschaftlich" unequal,
    .all [fact principalSource "Die wirtschaftlichen Verhältnisse beider geschiedenen Ehegatten sind berücksichtigt" examined,
      fact principalSource "Die konkret bewertete Verwertung dieses Vermögensstamms wäre unbillig" unfair]]
  | .currentlyAvailable .yes => .bottom
  | .disputed => fact principalSource "Die Voraussetzungen der Verwertung des ausdrücklich bezeichneten Vermögensstamms sind streitig" .disputed
  | _ => gap principalSource "Ob Verwertung erforderlich, wirtschaftlich und billig wäre, ist für diese Position rechtlich geprüft"]

def DebtorAsset.contribution (a : DebtorAsset) (r : Review) : Guard × Nat :=
  if (a.excused r).established then (a.excused r,0)
  else
    let (guard,cents) := match a.holding with
      | .currentlyAvailable qualified =>
        (fact capacitySource "Dieser konkret bezeichnete Teil des Vermögensstamms kann bereits für den Unterhalt eingesetzt werden"
          qualified,a.legallyAvailableCents)
      | .requiresRealization legallyMeasured .. =>
        (.all [.deny (a.excused r),fact capacitySource "Der aus Verwertung konkret rechtlich einsetzbare Betrag ist bestimmt"
          (PostDivorceNeed.trueOrOpen legallyMeasured)],a.legallyAvailableCents)
      | .notAvailable unavailable =>
        (fact capacitySource "Die Position kann nach konkreter rechtlicher Prüfung nicht eingesetzt werden" unavailable,0)
      | .unknown => (gap capacitySource "Die konkrete Verwendbarkeit dieser Position des Vermögensstamms ist geprüft",0)
      | .disputed => (fact capacitySource "Die Verfügbarkeit derselben Position des Vermögensstamms ist streitig" .disputed,0)
    (.all [a.scope r,guard],cents)

def DebtorAsset.rules (a : DebtorAsset) (r : Review) : List (Branch String) :=
  let (g,n) := a.contribution r
  let outcome := if g.established then s!"Für die konkrete Leistungsfähigkeitsprüfung sind {n} Cent aus dieser Vermögensposition zu berücksichtigen."
    else "Der rechtlich einsetzbare Wert der konkreten Vermögensposition ist bestimmt."
  [emit "post-divorce-obligor-may-retain-principal-when-realization-excused" a.position
      "Der Verpflichtete braucht den bezeichneten Vermögensstamm wegen konkret festgestellter Unwirtschaftlichkeit oder Unbilligkeit nicht zu verwerten."
      [principalSource] (a.excused r) (some r.claimedAt),
   emit "post-divorce-obligor-principal-current-contribution-measured" a.position outcome
      [capacitySource,principalSource] g (some r.claimedAt)]

structure CapacityAmounts where
  context : AmountContext
  debtor : String
  supportOwedBeforeThisLimitationCents : Nat
  confirmedAvailableEarningsCents : Nat
  adequateOwnMaintenanceCents : Nat
  relevantOtherObligationsCents : Nat
  boundPreliminarySupportAmountVerified : Evidence := .unknown
  legallyAvailableEarningsConfirmed : Evidence := .unknown
  legallyAppropriateOwnMaintenanceConfirmed : Evidence := .unknown
  allRelevantOtherObligationsLegallyMeasured : Evidence := .unknown
  protectedOwnNeedAndOtherObligationsDoNotOverlap : Evidence := .unknown
  deriving Repr

def CapacityAmounts.measured (a : CapacityAmounts) (r : Review) : Guard :=
  if !a.context.equalsCase r || a.debtor != r.key.debtor then
    gap capacitySource "Einkünfte, Eigenbedarf und sonstige Verpflichtungen gehören dem gesuchten Unterhaltsschuldner im selben Zeitraum"
  else .all [r.scope capacitySource,
    fact capacitySource "Die ohne diese Leistungsgrenze geschuldete Höhe ist für diesen konkreten Teil bestimmt"
      (PostDivorceNeed.trueOrOpen a.boundPreliminarySupportAmountVerified),
    fact capacitySource "Die verfügbaren Erwerbseinkünfte des konkret Verpflichteten sind rechtlich beziffert"
      (PostDivorceNeed.trueOrOpen a.legallyAvailableEarningsConfirmed),
    fact capacitySource "Der angemessene eigene Unterhalt des Verpflichteten ist rechtlich beziffert"
      (PostDivorceNeed.trueOrOpen a.legallyAppropriateOwnMaintenanceConfirmed),
    fact capacitySource "Die in diesem Zeitraum rechtlich maßgeblichen sonstigen Verbindlichkeiten sind gesammelt und beziffert"
      (PostDivorceNeed.trueOrOpen a.allRelevantOtherObligationsLegallyMeasured),
    fact capacitySource "Eigener angemessener Unterhalt und sonstige Verbindlichkeiten werden in der Prüfung getrennt angesetzt"
      (PostDivorceNeed.trueOrOpen a.protectedOwnNeedAndOtherObligationsDoNotOverlap)]

def CapacityAmounts.requiredAtFullPay (a : CapacityAmounts) : Nat :=
  a.supportOwedBeforeThisLimitationCents + a.adequateOwnMaintenanceCents + a.relevantOtherObligationsCents

structure MeansReview where
  context : AmountContext
  existingSupportObligationForThisPortionEstablished : Evidence := .unknown
  measured : Option CapacityAmounts := none
  assets : List DebtorAsset := []
  assetPartsAndEarningsLegallySeparate : Evidence := .unknown
  allRelevantAssetsReviewed : Evidence := .unknown
  fullSupportWouldEndangerAdequateOwnMaintenanceLegallyAssessed : Evidence := .unknown
  deriving Repr

def MeansReview.assetKeys (m : MeansReview) : List (String × String) :=
  (m.assets.map fun a => (a.property,a.position)).eraseDups

def MeansReview.assetValues (m : MeansReview) (r : Review) (key : String × String) : Guard × Nat :=
  let items := m.assets.filter (fun a => (a.property,a.position) == key)
  let possibilities := items.map (·.contribution r)
  let immediate := items.filterMap fun a =>
    if !(a.scope r).established then none
    else match a.holding with
      | .currentlyAvailable e => some e
      | _ => none
  let confirmed := (possibilities.filterMap (fun (g,n) => if g.established then some n else none)).eraseDups
  if immediate.contains .disputed || (immediate.contains .yes && immediate.contains .no) ||
      possibilities.any (fun (g,_) => g.gaps.any (·.evidence == .disputed)) then
    (fact principalSource "Die Einsatzbarkeit der genau zugeordneten Vermögensposition ist streitig" .disputed,0)
  else match confirmed with
  | [value] => (.any ((possibilities.filter fun (g,n) => g.established && n == value).map (·.1)),value)
  | [] => (gap principalSource "Der Wert dieser Vermögensposition für den konkret geprüften Unterhalt ist offen",0)
  | _ => (fact principalSource "Unter derselben Vermögensposition stehen verschiedene bestätigt einsetzbare Beträge" .disputed,0)

def MeansReview.confirmedAssetTotal (m : MeansReview) (r : Review) : Nat :=
  (m.assetKeys.map fun k => let (g,value) := m.assetValues r k; if g.established then value else 0).sum

def MeansReview.assetsAllMeasured (m : MeansReview) (r : Review) : Guard := .all [
  fact capacitySource "Alle relevanten Vermögenswerte des Verpflichteten sind für diesen Zeitraum geprüft"
    (PostDivorceNeed.trueOrOpen m.allRelevantAssetsReviewed),
  .all (m.assetKeys.map fun k => (m.assetValues r k).1)]

def MeansReview.calculateRisk (m : MeansReview) (r : Review) : Guard :=
  let amountsScope := fact capacitySource "Eigenständig angesetzte Einkünfte und Vermögenspositionen decken sich in der Rechnung nicht"
    (PostDivorceNeed.trueOrOpen m.assetPartsAndEarningsLegallySeparate)
  match m.measured with
  | none => gap capacitySource "Eine rechtlich bezifferte Vergleichsrechnung zu Leistungsfähigkeit und angemessenem Eigenbedarf liegt vor"
  | some a =>
    let base := Guard.all [a.measured r,amountsScope]
    if !base.established then base
    else if a.supportOwedBeforeThisLimitationCents == 0 then
      fact capacitySource "Ein bestätigter Nullbetrag steht im Widerspruch zur behaupteten bestehenden Zahlungspflicht des geprüften Umfangs"
        .disputed
    else
      let available := a.confirmedAvailableEarningsCents + m.confirmedAssetTotal r
      let necessary := a.requiredAtFullPay
      if necessary ≤ available then .all [
        base,.all ((m.assetKeys.map fun k => (m.assetValues r k).1).filter (·.established)),
        .check s!"Die bestätigten {available} Cent decken den Gesamtbedarf von {necessary} Cent ohne Gefährdung des eigenen angemessenen Unterhalts" false]
      else .all [
        base,m.assetsAllMeasured r,
        .check s!"Die verfügbaren {available} Cent unterschreiten den Bedarf bei voller Leistung von {necessary} Cent" true]

def MeansReview.scope (m : MeansReview) (r : Review) : Guard :=
  if !m.context.equalsCase r then gap capacitySource "Die Leistungsfähigkeit wird für genau den geprüften bestehenden Unterhaltsteil beurteilt"
  else .all [r.scope capacitySource,
    fact capacitySource "Die gesetzliche Unterhaltspflicht vor Prüfung der Leistungsfähigkeit steht in diesem konkreten Umfang fest"
      m.existingSupportObligationForThisPortionEstablished]

def MeansReview.endangered (m : MeansReview) (r : Review) : Guard :=
  let numeric := m.calculateRisk r
  let legal := m.fullSupportWouldEndangerAdequateOwnMaintenanceLegallyAssessed
  .all [m.scope r,
    if (numeric.established && legal == .no) || (numeric.established false && legal == .yes) || legal == .disputed then
      fact capacitySource "Die Vergleichsrechnung und die konkret beurteilte Gefahr für den eigenen Unterhalt widersprechen sich" .disputed
    else if numeric.established || numeric.established false || numeric.gaps.any (·.evidence == .disputed) then numeric
    else if legal == .yes || legal == .no then
      fact capacitySource "Gefährdung des eigenen angemessenen Unterhalts bei voller Leistung ist für den konkreten Umfang anderweitig rechtlich beurteilt"
        legal
    else numeric]

def MeansReview.rules (m : MeansReview) (r : Review) : List (Branch String) :=
  [emit "post-divorce-full-payment-endangers-obligors-own-maintenance" r.key.portion
      "Volle Zahlung würde im geprüften Umfang den eigenen angemessenen Unterhalt des Verpflichteten gefährden."
      [capacitySource,principalSource] (m.endangered r) (some r.claimedAt)] ++
  m.assets.flatMap (·.rules r)

structure EquitablePortion where
  context : AmountContext
  needsOfBothFormerSpousesActuallyTakenIntoAccount : Evidence := .unknown
  earningsAndPropertyOfBothFormerSpousesActuallyTakenIntoAccount : Evidence := .unknown
  paymentInThisExtentLegallyEquitable : Evidence := .unknown
  equitableCents : Option Nat := none
  chosenAmountLegallyDetermined : Evidence := .unknown
  deriving Repr

def EquitablePortion.ground (e : EquitablePortion) (m : MeansReview) (r : Review) : Guard :=
  if !e.context.equalsCase r then
    gap capacitySource "Die Billigkeitsbemessung betrifft denselben gesetzlichen Unterhaltsteil, Schuldner und Zeitraum"
  else .all [m.endangered r,
    fact capacitySource "Die Bedürfnisse beider geschiedenen Ehegatten wurden bei dieser Zahlung berücksichtigt"
      e.needsOfBothFormerSpousesActuallyTakenIntoAccount,
    fact capacitySource "Die Erwerbs- und Vermögensverhältnisse beider geschiedenen Ehegatten wurden berücksichtigt"
      e.earningsAndPropertyOfBothFormerSpousesActuallyTakenIntoAccount,
    fact capacitySource "Im konkret beschriebenen Umfang entspricht die Unterhaltsleistung nach dieser Abwägung der Billigkeit"
      e.paymentInThisExtentLegallyEquitable]

def EquitablePortion.measured (e : EquitablePortion) (m : MeansReview) (r : Review) : Guard := .all [
  e.ground m r,
  match e.equitableCents with
  | none => gap capacitySource "Die nach Billigkeit noch geschuldete Leistung ist in dieser konkreten Unterhaltssache beziffert"
  | some n => .all [
    fact capacitySource "Der genau bestimmte Teilbetrag ist aus der konkret geprüften Billigkeitsbemessung abgeleitet"
      (PostDivorceNeed.trueOrOpen e.chosenAmountLegallyDetermined),
    match m.measured with
    | some prior =>
      if (prior.measured r).established && e.chosenAmountLegallyDetermined == .yes && prior.supportOwedBeforeThisLimitationCents < n then
        fact capacitySource "Der behauptete Billigkeitsbetrag übersteigt den bestätigt geschuldeten Betrag vor der Beschränkung" .disputed
      else .top
    | none => .top]]

def EquitablePortion.amountCents (e : EquitablePortion) (m : MeansReview) (r : Review) : Option Nat :=
  if (e.measured m r).established then e.equitableCents else none

def EquitablePortion.rules (e : EquitablePortion) (m : MeansReview) (r : Review) : List (Branch String) :=
  let t := some r.claimedAt
  let value := match e.amountCents m r with
    | some cents => s!"Im konkret geprüften Billigkeitsumfang bleibt eine Leistung von {cents} Cent geschuldet."
    | none => "Die Zahlungshöhe nach der konkret beurteilten Billigkeit ist beziffert."
  [emit "post-divorce-support-only-to-equitable-extent-after-capacity-review" r.key.portion
      "Angesichts der Gefährdung seines angemessenen Eigenunterhalts muss der Verpflichtete nur im rechtlich beurteilten Billigkeitsumfang leisten."
      [capacitySource] (e.ground m r) t,
   emit "post-divorce-equitable-liability-measured" r.key.portion value
      [capacitySource] (e.measured m r) t]

end GermanLegalLean.BGB.PostDivorceCapacity
