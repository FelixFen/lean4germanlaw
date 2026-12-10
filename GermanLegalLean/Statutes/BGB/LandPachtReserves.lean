import GermanLegalLean.Statutes.BGB.LandPachtReturn

namespace GermanLegalLean.BGB.LandPachtReserves

open AvoidanceGrounds (Moment Observation)
open PachtContracts (branch fact gap relate sameMoment)
open LandPachtUseChanges (MatterRef before)
open LandPachtReturn (ReturnContext)

abbrev reserveSource := "bgb.596b.1.1.leave-available-products-needed-through-next-harvest"
abbrev surplusSource := "bgb.596b.2.1.reimbursement-for-required-excess-quantity-or-quality"

structure ProductRef where
  pacht : MatterRef
  product : String
  unit : String
  deriving Repr, BEq

structure FarmReserve where
  context : ReturnContext
  key : ProductRef
  stockAssessedAt : Observation
  nextHarvest : Moment
  availableUnitsAtEnd : Nat
  unitsRequiredUntilHarvest : Nat
  farmAsAUnitIsLeased : Evidence := .unknown
  isAvailableAgriculturalProduct : Evidence := .unknown
  nextHarvestAndNeedLegallyDetermined : Evidence := .unknown
  deriving Repr

def FarmReserve.requiredUnits (r : FarmReserve) : Nat := min r.availableUnitsAtEnd r.unitsRequiredUntilHarvest

def FarmReserve.owed (r : FarmReserve) : Guard :=
  let c := r.context
  let ending := c.ended reserveSource
  if !ending.established then ending
  else if r.key.pacht != c.link.matter then gap reserveSource "Erzeugnis und betriebliche Versorgung gehören zu genau dieser Pacht"
  else .all [ending,.check "Landwirtschaftliches Erzeugnis und vergleichbare Mengeneinheit sind konkret bezeichnet"
      (!r.key.product.isEmpty && !r.key.unit.isEmpty),
    relate r.stockAssessedAt c.endFile.ended sameMoment reserveSource "Bestand der Erzeugnisse ist zum rechtlichen Pachtende ermittelt",
    before c.endFile.ended (.occurred r.nextHarvest) reserveSource "Nächste Ernte liegt zeitlich nach dem rechtlichen Pachtende",
    fact reserveSource "Der Pächter hat nach rechtlicher Einordnung einen Betrieb gepachtet" r.farmAsAUnitIsLeased,
    fact reserveSource "Die angegebenen Erzeugnisse sind bei Beendigung als landwirtschaftliche Erzeugnisse dieses Betriebs vorhanden"
      r.isAvailableAgriculturalProduct,
    fact reserveSource "Nächste Ernte und der konkret für die Fortführung der Wirtschaft bis dahin nötige Bedarf sind ermittelt"
      r.nextHarvestAndNeedLegallyDetermined,
    .check s!"Zurückzulassender vorhandener Bedarf beträgt {r.requiredUnits} {r.key.unit}" (r.requiredUnits > 0)]

structure InitialStock where
  key : ProductRef
  beginning : Observation
  receivedUnits : Nat
  receiptOrAbsenceLegallyDetermined : Evidence := .unknown
  deriving Repr

def InitialStock.verified (i : InitialStock) (r : FarmReserve) : Guard :=
  if i.key != r.key then gap surplusSource "Vergleich verwendet dasselbe Erzeugnis und dieselbe Mengeneinheit"
  else .all [
    i.beginning.seen r.context.link.lease.asOf "Rechtlich festgestellter Anfangsbestand der Pacht" [surplusSource],
    relate i.beginning r.context.link.lease.interval.begins sameMoment surplusSource "Übernahmebefund gehört zum rechtlichen Beginn genau dieses Pachtverhältnisses",
    fact surplusSource "Höhe der übernommenen Menge oder vollständiges Fehlen einer Übernahme ist ausdrücklich festgestellt"
      i.receiptOrAbsenceLegallyDetermined]

structure StockSurplus where
  startingStock : InitialStock
  qualityOfRequiredStockIsBetter : Evidence := .unknown
  deriving Repr

def StockSurplus.extraUnits (s : StockSurplus) (r : FarmReserve) : Nat :=
  r.requiredUnits - s.startingStock.receivedUnits

def StockSurplus.eligible (s : StockSurplus) (r : FarmReserve) : Guard :=
  let start := s.startingStock.verified r
  if !start.established then .all [r.owed,start]
  else .all [r.owed,start,
    .any [.check s!"Gesetzlich erforderlicher Bestand übersteigt die Anfangsübernahme um {s.extraUnits r} {r.key.unit}"
      (s.extraUnits r > 0),
      if s.startingStock.receivedUnits == 0 then .bottom
      else fact surplusSource "Die gesetzlich zurückzulassenden Erzeugnisse sind im konkreten Vergleich von besserer Beschaffenheit"
        s.qualityOfRequiredStockIsBetter]]

structure StockLeft where
  key : ProductRef
  atReturn : Observation
  unitsLeft : Nat
  providedForThisFarmAtEnd : Evidence := .unknown
  deriving Repr

def StockLeft.fulfilled (l : StockLeft) (r : FarmReserve) : Guard :=
  if l.key != r.key then gap reserveSource "Hinterlassener Bestand betrifft dasselbe Erzeugnis und dieselbe Mengeneinheit"
  else .all [r.owed,
    l.atReturn.seen r.context.link.lease.asOf "Tatsächlich für die Weiterbewirtschaftung bereitgestellter Bestand" [reserveSource],
    relate r.context.endFile.ended l.atReturn Moment.noLaterThan reserveSource "Feststellung der Rücklassung betrifft die Abwicklung dieses Pachtendes",
    fact reserveSource "Der Pächter ließ die bezeichnete Menge für die Weiterbewirtschaftung aus dem bei Beendigung vorhandenen Bestand zurück"
      l.providedForThisFarmAtEnd,
    .check "Der bezeichnete Bestand erreicht die gesetzlich zurückzulassende Menge" (r.requiredUnits ≤ l.unitsLeft),
    if l.unitsLeft ≤ r.availableUnitsAtEnd then .top
    else fact reserveSource "Ermittelter verfügbarer Bestand und tatsächlich zurückgelassene Menge widersprechen einander" .disputed]

structure ReserveValuation where
  key : ProductRef
  valuedAtEnd : Observation
  statutoryUnitsCounted : Nat
  amountCents : Nat
  valuesOnlyRequiredQuantityOrQualityDifference : Evidence := .unknown
  deriving Repr

def ReserveValuation.payable (v : ReserveValuation) (r : FarmReserve) (s : StockSurplus) (l : StockLeft) : Guard :=
  let eligible := s.eligible r
  if !eligible.established then eligible
  else if v.key != r.key then gap surplusSource "Bewertung betrifft genau den gesetzlich zurückzulassenden Bestand"
  else .all [eligible,l.fulfilled r,
    relate v.valuedAtEnd r.context.endFile.ended sameMoment surplusSource "Der ermittelte Unterschiedswert bezieht sich auf das rechtliche Pachtende",
    .check "Nur die gesetzlich geschuldete Menge bildet den Bezugsbestand der Bewertung" (v.statutoryUnitsCounted == r.requiredUnits),
    .check "Ein positiver Wert der erforderlichen Mehrmenge oder Qualitätsverbesserung ist bezeichnet" (v.amountCents > 0),
    fact surplusSource "Bewertet ist nur der pflichtgemäße Mehrumfang in Menge oder Beschaffenheit gegenüber der Anfangsübernahme"
      v.valuesOnlyRequiredQuantityOrQualityDifference]

def reserveFindings (r : FarmReserve) (s : StockSurplus) (l : StockLeft) (v : ReserveValuation) : List (Branch String) :=
  let a := r.context.link.lease
  let owed := r.owed
  let payment := v.payable r s l
  [branch "land-pacht-reserves" "reserve-owed"
    (if owed.established then s!"Der Pächter muss {r.requiredUnits} {r.key.unit} des bezeichneten Erzeugnisses für die Fortführung bis zur nächsten Ernte zurücklassen."
     else "Der Pächter schuldet einen betrieblich erforderlichen Bestand bis zur nächsten Ernte.")
    a [reserveSource] owed,
   branch "land-pacht-reserves" "reserve-left" "Der für die Fortführung gesetzlich geschuldete Bestand wurde zurückgelassen."
     a [reserveSource] (l.fulfilled r),
   branch "land-pacht-reserves" "surplus-eligible" "Die erforderliche Mehrmenge oder bessere Beschaffenheit gegenüber der Anfangsübernahme begründet einen Wertersatzanspruch."
     a [surplusSource] (s.eligible r),
   branch "land-pacht-reserves" "surplus-valuation"
     (if payment.established then s!"Der konkret geschuldete und zurückgelassene Mehrumfang ist in Höhe von {v.amountCents} Cent zu ersetzen."
      else "Der Wert der gesetzlich zurückzulassenden Mehrmenge oder besseren Beschaffenheit ist im konkret geprüften Umfang zu ersetzen.")
     a [surplusSource] payment]

namespace Examples

open PachtContracts.Examples (review parcel)
open LandPachtUseChanges.Examples (link openBy)
open PachtEnding.Examples (civil)

private def ends := civil 2027 7 1
private def starts := civil 2025 1 1
private def reviewAt := {review with asOf := civil 2027 8 12,conclusion := .occurred (civil 2024 12 1),interval := {
  review.interval with begins := .occurred starts,ended := some ends,statusThrough := civil 2027 8 12}}
private def f := link "Futterweizen für den Betriebsfortgang" reviewAt
private def endRecord : ReturnContext := ⟨f,⟨parcel,.occurred ends,"Ablauf Betriebspacht",.yes⟩⟩
private def product : ProductRef := ⟨f.matter,"Futterweizen","kg"⟩
private def reserve : FarmReserve := ⟨endRecord,product,.occurred ends,civil 2027 8 25,120,75,.yes,.yes,.yes⟩
private def noInitial : StockSurplus := ⟨⟨product,.occurred starts,0,.yes⟩,.no⟩
private def equalInitial : StockSurplus := ⟨⟨product,.occurred starts,75,.yes⟩,.no⟩
private def bequeathed : StockLeft := ⟨product,.occurred ends,100,.yes⟩
private def value : ReserveValuation := ⟨product,.occurred ends,75,18500,.yes⟩

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem reserve_quantity_uses_business_scope_available_stock_and_need_through_harvest :
    reserve.requiredUnits = 75 ∧ reserve.owed.established = true ∧
    {reserve with availableUnitsAtEnd := 50}.requiredUnits = 50 ∧
    {reserve with farmAsAUnitIsLeased := .no}.owed.established false = true ∧
    {reserve with nextHarvest := civil 2027 6 30}.owed.established false = true ∧
    openBy {reserve with nextHarvestAndNeedLegallyDetermined := .disputed}.owed = true ∧
    (bequeathed.fulfilled reserve).established = true ∧
    ({bequeathed with unitsLeft := 70}.fulfilled reserve).established false = true := by decide

theorem reimbursement_compares_actual_initial_stock_and_the_legally_required_retained_stock :
    (noInitial.eligible reserve).established = true ∧ noInitial.extraUnits reserve = 75 ∧
    (value.payable reserve noInitial bequeathed).established = true ∧
    (equalInitial.eligible reserve).established false = true ∧
    (value.payable reserve equalInitial bequeathed).established false = true ∧
    ({equalInitial with qualityOfRequiredStockIsBetter := .yes}.eligible reserve).established = true ∧
    (value.payable reserve {equalInitial with qualityOfRequiredStockIsBetter := .yes} bequeathed).established = true ∧
    ({value with statutoryUnitsCounted := 100}.payable reserve noInitial bequeathed).established false = true ∧
    openBy ({noInitial with startingStock := {noInitial.startingStock with key := {product with unit := "Säcke"}}}.eligible reserve) = true := by decide

private def row (id desc : String) (r : FarmReserve) (s : StockSurplus)
    (l : StockLeft := bequeathed) (v : ReserveValuation := value) : PackageCase :=
  ⟨"LPSR-" ++ id,desc,reserveFindings r s l v,reviewAt.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  row "KEINE-ANFANGSUEBERNAHME" "Der Pächter übernahm anfangs keinen Futterweizen. Von 120 Kilogramm bei Beendigung werden 75 Kilogramm bis zur nächsten Ernte benötigt." reserve noInitial,
  row "VORHANDENER-BESTAND-UNTER-BEDARF" "Bis zur Ernte werden 75 Kilogramm benötigt. Bei Beendigung stehen nur 50 Kilogramm zur Verfügung, die vollständig zurückgelassen werden."
    {reserve with availableUnitsAtEnd := 50} noInitial {bequeathed with unitsLeft := 50} {value with statutoryUnitsCounted := 50},
  row "EINZELNE-FLAECHE" "Gegenstand des Vertrags ist ein einzelnes Ackergrundstück. Eine Betriebspacht liegt rechtlich nicht vor."
    {reserve with farmAsAUnitIsLeased := .no} noInitial,
  row "FREIWILLIGE-MEHRMENGE" "Der Pächter hat 75 Kilogramm gleicher Qualität übernommen und muss 75 Kilogramm zurücklassen. Tatsächlich lässt er 100 Kilogramm zurück."
    reserve equalInitial,
  row "BESSERE-BESCHAFFENHEIT" "Die erforderlichen 75 Kilogramm haben eine bessere Beschaffenheit als die 75 Kilogramm bei Übernahme."
    reserve {equalInitial with qualityOfRequiredStockIsBetter := .yes},
  row "ZU-VIEL-BEWERTET" "Die Bewertung erfasst 100 Kilogramm. Gesetzlich benötigt werden 75 Kilogramm."
    reserve noInitial bequeathed {value with statutoryUnitsCounted := 100},
  row "ANFANGSBESTAND-ANDERE-EINHEIT" "Die Anfangsakte erfasst Säcke ohne rechtlich geklärte Vergleichbarkeit mit dem Endbestand in Kilogramm."
    reserve {noInitial with startingStock := {noInitial.startingStock with key := {product with unit := "Säcke"}}}]

end Examples

def package : Package := ⟨"land-pacht-reserves","Rücklassung betrieblicher Erzeugnisse nach § 596b BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtReserves
