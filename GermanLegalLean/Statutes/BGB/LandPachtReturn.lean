import GermanLegalLean.Statutes.BGB.LandPachtTerms

namespace GermanLegalLean.BGB.LandPachtReturn

open AvoidanceGrounds (Moment Observation)
open PachtContracts (branch fact gap relate sameMoment)
open LandPachtUseChanges (LandMatter MatterRef before)
open PachtEnding (PachtYear)

abbrev returnSource := "bgb.596.1.1.return-in-condition-of-continued-proper-management"
abbrev retentionSource := "bgb.596.2.1.no-retention-of-land-for-claims-against-lessor"
abbrev thirdSource := "bgb.596.3.1.lessor-may-demand-return-from-third-user"
abbrev fruitsSource := "bgb.596a.1.1.value-of-unseparated-fruits-at-early-end"
abbrev riskSource := "bgb.596a.1.2.allowance-for-harvest-risk"
abbrev costSource := "bgb.596a.2.1.proper-costs-if-value-is-seasonally-unascertainable"
abbrev timberSource := "bgb.596a.3.1.value-of-planned-uncut-wood"
abbrev excessSource := "bgb.596a.3.2.value-of-harvest-exceeding-proper-forestry"
abbrev timberDamageSource := "bgb.596a.3.3.further-damage-from-overcutting-preserved"
abbrev delaySource := "bgb.597.1.1.agreed-rent-as-compensation-for-period-of-withholding"
abbrev delayDamageSource := "bgb.597.1.2.further-damage-from-withholding-preserved"

structure ReturnContext where
  link : LandMatter
  endFile : PachtContracts.PachtEnding
  deriving Repr

def ReturnContext.ended (c : ReturnContext) (src : String) : Guard :=
  let ending := Guard.all [c.link.scope src,c.endFile.proven c.link.lease src]
  if !ending.established then ending
  else
    match c.link.lease.interval.ended,c.endFile.ended.when? with
    | some inPachtFile,some inEndFile =>
      if sameMoment inPachtFile inEndFile then ending
      else fact src s!"Die Akten bestimmen dasselbe rechtliche Pachtende widersprüchlich mit {inPachtFile.display} und {inEndFile.display}" .disputed
    | _,_ => ending

structure ReturnReview where
  context : ReturnContext
  handedBack : Observation
  effectiveReturnOfSameProperty : Evidence := .unknown
  conditionMatchesOngoingProperCare : Evidence := .unknown
  deriving Repr

def ReturnReview.owed (r : ReturnReview) : Guard := r.context.ended returnSource

def ReturnReview.returned (r : ReturnReview) (src : String) : Guard :=
  let ending := r.context.ended src
  if !ending.established then ending
  else .all [ending,
    r.handedBack.seen r.context.link.lease.asOf "Die Pachtsache wurde tatsächlich zurückgegeben" [src],
    relate r.context.endFile.ended r.handedBack Moment.noLaterThan src "Rückgabe bezieht sich zeitlich auf die Beendigung dieser Pacht",
    fact src "Rückgabe gerade dieser Pachtsache ist rechtlich vollständig" r.effectiveReturnOfSameProperty]

def ReturnReview.inProperCondition (r : ReturnReview) : Guard := .all [r.returned returnSource,
  fact returnSource "Zustand entspricht der ordnungsmäßigen Bewirtschaftung bis zur konkreten Rückgabe"
    r.conditionMatchesOngoingProperCare]

structure RetentionDemand where
  key : MatterRef
  holder : String
  debtorOfOwnClaim : String
  reasonIsClaimAgainstThisLessor : Evidence := .unknown
  asserted : Observation
  deriving Repr

def RetentionDemand.excluded (r : RetentionDemand) (c : ReturnContext) : Guard := .all [
  c.ended retentionSource,c.link.lease.parcel retentionSource,
  if r.key == c.link.matter then .top else gap retentionSource "Zurückbehaltung betrifft genau das zurückzugebende Grundstück",
  .check "Pächter macht Zurückbehaltung wegen eines Anspruchs gegen den Verpächter geltend"
    (r.holder == c.link.lease.ref.tenant && r.debtorOfOwnClaim == c.link.lease.ref.landlord),
  r.asserted.seen c.link.lease.asOf "Der konkrete Grund der Zurückbehaltung ist erhoben" [retentionSource],
  fact retentionSource "Zurückbehaltung am Grundstück wird auf eigene Ansprüche gegen genau diesen Verpächter gestützt"
    r.reasonIsClaimAgainstThisLessor]

structure ThirdUse where
  key : MatterRef
  tenant : String
  third : String
  granted : Observation
  tenantGrantedUseOfSameProperty : Evidence := .unknown
  deriving Repr

def ThirdUse.lessorMayRecover (t : ThirdUse) (c : ReturnContext) : Guard :=
  let ending := c.ended thirdSource
  if !ending.established then ending
  else .all [ending,
    if t.key == c.link.matter then .top else gap thirdSource "Die Gebrauchsüberlassung betrifft dieselbe zurückverlangte Pachtsache",
    .check "Der bezeichnete Drittnutzer ist vom Verpächter und Pächter verschieden"
      (t.tenant == c.link.lease.ref.tenant && !t.third.isEmpty && t.third != t.tenant && t.third != c.link.lease.ref.landlord),
    t.granted.seen c.link.lease.asOf "Der Pächter hat die Pachtsache dem Dritten zur Nutzung überlassen" [thirdSource],
    before t.granted c.endFile.ended thirdSource "Überlassung zur Nutzung erfolgte noch während der Pacht",
    fact thirdSource "Die Nutzungsüberlassung erfolgte durch den Pächter für genau die zurückverlangte Sache" t.tenantGrantedUseOfSameProperty]

structure EarlyEnd where
  context : ReturnContext
  year : PachtYear
  deriving Repr

private def strictlyEarlier (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a

def EarlyEnd.beforePachtYearEnd (e : EarlyEnd) (src : String) : Guard :=
  let ending := e.context.ended src
  if !ending.established then ending
  else .all [ending,e.year.applies e.context.link.lease src,
    relate (.occurred ⟨e.year.yearStart,0⟩) e.context.endFile.ended strictlyEarlier src "Pacht endet im laufenden Pachtjahr nach dessen Beginn",
    relate e.context.endFile.ended (.occurred ⟨e.year.firstDateAfterYear,0⟩) strictlyEarlier src "Pacht endet vor Ablauf des Pachtjahrs"]

structure CropReview where
  key : MatterRef
  batch : String
  remainedUnseparatedAtEnd : Evidence := .unknown
  properTimeToSeparate : Observation
  separationDateUnderProperManagement : Evidence := .unknown
  deriving Repr

def CropReview.preciselyEligible (f : CropReview) (e : EarlyEnd) (src : String) : Guard := .all [
  e.beforePachtYearEnd src,
  if f.key == e.context.link.matter && !f.batch.isEmpty then .top
  else gap src "Früchte sind der Pachtsache und einer identifizierten Ernte zugeordnet",
  fact src "Diese Früchte waren bei Beendigung noch nicht getrennt" f.remainedUnseparatedAtEnd,
  fact src "Nach den Regeln ordnungsmäßiger Bewirtschaftung wären genau diese Früchte zum bezeichneten Zeitpunkt zu trennen"
    f.separationDateUnderProperManagement,
  relate f.properTimeToSeparate (.occurred ⟨e.year.firstDateAfterYear,0⟩) strictlyEarlier src
    "Der nach ordnungsmäßiger Bewirtschaftung vorgesehene Trennzeitpunkt liegt vor Ablauf des Pachtjahrs"]

structure CashValuation where
  key : MatterRef
  subject : String
  valuesAtEarlyEnd : Observation
  netCents : Nat
  legallyAssessedForSameQuantityAtEnd : Evidence := .unknown
  harvestRiskAdequatelyConsidered : Evidence := .unknown
  deriving Repr

def CashValuation.endDateMatches (v : CashValuation) (e : EarlyEnd) (src : String) : Guard :=
  relate v.valuesAtEarlyEnd e.context.endFile.ended sameMoment src "Bewertung ist auf das konkrete Pachtende bezogen"

def CashValuation.applies (v : CashValuation) (e : EarlyEnd) (subject : String) (src : String) : Guard :=
  if v.key != e.context.link.matter || v.subject != subject then
    gap src "Bewertung erfasst genau die gesetzlich bezeichnete Menge"
  else .all [v.endDateMatches e src,
    fact src "Nettowert wurde für genau diese Menge und diesen Zeitpunkt rechtlich bestimmt" v.legallyAssessedForSameQuantityAtEnd,
    fact (if src == fruitsSource then riskSource else src) "Das konkrete Ernterisiko ist bei der Wertbestimmung angemessen berücksichtigt"
      v.harvestRiskAdequatelyConsidered]

structure AssessedExpenses where
  key : MatterRef
  subject : String
  spentCents : Nat
  properManagementCents : Nat
  expenseAndScopeLegallyAssessed : Evidence := .unknown
  deriving Repr

def AssessedExpenses.applies (a : AssessedExpenses) (e : EarlyEnd) (subject : String) : Guard :=
  if a.key != e.context.link.matter || a.subject != subject then gap costSource "Aufwendungen beziehen sich auf dieselben Früchte"
  else .all [.check "Erstattungsbetrag ordnungsmäßiger Aufwendungen überschreitet tatsächliche Aufwendungen nicht"
      (a.properManagementCents ≤ a.spentCents),
    fact costSource "Dem Pächter sind diese Aufwendungen auf die Früchte entstanden und ihr Ersatzumfang entspricht ordnungsmäßiger Bewirtschaftung"
      a.expenseAndScopeLegallyAssessed]

inductive HarvestFile where
  | valued (value : CashValuation)
  | seasonallyIndeterminable (valuationImpossibleBySeason : Evidence) (costs : AssessedExpenses)
  | unknown | disputed
  deriving Repr

def HarvestFile.valueOwed (h : HarvestFile) (e : EarlyEnd) (f : CropReview) : Guard :=
  let qualifying := f.preciselyEligible e fruitsSource
  if !qualifying.established then qualifying
  else .all [qualifying,
    match h with
    | .valued value => value.applies e f.batch fruitsSource
    | .seasonallyIndeterminable .yes _ => fact fruitsSource "Der Wert ist aus jahreszeitlichen Gründen feststellbar" .no
    | .seasonallyIndeterminable .disputed _ => fact fruitsSource "Jahreszeitlich bedingte Wertermittlung ist streitig" .disputed
    | .seasonallyIndeterminable _ _ => gap fruitsSource "Der Wert dieser Ernte wurde rechtlich ermittelt"
    | .unknown => gap fruitsSource "Rechtlich ermittelter Wert der Ernte unter Berücksichtigung des Ernterisikos"
    | .disputed => fact fruitsSource "Ermittlung des Erntewerts ist streitig" .disputed]

def HarvestFile.costsOwed (h : HarvestFile) (e : EarlyEnd) (f : CropReview) : Guard :=
  let qualifying := f.preciselyEligible e costSource
  if !qualifying.established then qualifying
  else .all [qualifying,
    match h with
    | .valued value =>
      if value.key != e.context.link.matter || value.subject != f.batch then
        gap costSource "Bewertung betrifft dieselbe Ernte"
      else
        let dated := value.endDateMatches e costSource
        if dated.established then
          match value.legallyAssessedForSameQuantityAtEnd with
          | .yes => fact costSource "Erntewert ist aus jahreszeitlichen Gründen nicht feststellbar" .no
          | .disputed => fact costSource "Feststellbarkeit des Werts ist streitig" .disputed
          | _ => gap costSource "Saisonale Ursache für die fehlende Wertbestimmung"
        else if dated.gaps.any (·.evidence == .disputed) then dated
        else gap costSource "Aus einer Bewertung zu einem anderen Stichtag folgt keine Feststellbarkeit des Erntewerts am Pachtende"
    | .seasonallyIndeterminable impossible costs => .all [
        fact costSource "Der Wert dieser Früchte ist gerade aus jahreszeitlich bedingten Gründen nicht bestimmbar" impossible,
        costs.applies e f.batch]
    | .unknown => gap costSource "Jahreszeitlich bedingte Nichtfeststellbarkeit des Werts und Höhe der Aufwendungen"
    | .disputed => fact costSource "Voraussetzungen für Aufwendungsersatz sind streitig" .disputed]

structure UncutTimber where
  key : MatterRef
  stand : String
  selectedForFelling : Evidence := .unknown
  notFelledAtEnd : Evidence := .unknown
  value : CashValuation
  deriving Repr

def UncutTimber.valueOwed (u : UncutTimber) (e : EarlyEnd) : Guard :=
  let earlyEnd := e.beforePachtYearEnd timberSource
  if !earlyEnd.established then earlyEnd
  else .all [earlyEnd,
    if u.key == e.context.link.matter && !u.stand.isEmpty then .top
    else gap timberSource "Holzbestand gehört genau zu dieser Landpacht",
    fact timberSource "Gerade dieses Holz war bei ordnungsmäßiger Bewirtschaftung noch vor Ablauf des Pachtjahrs zum Einschlag vorgesehen" u.selectedForFelling,
    fact timberSource "Vorgesehenes Holz war bei Beendigung noch nicht eingeschlagen" u.notFelledAtEnd,
    u.value.applies e u.stand timberSource]

structure ExcessFelling where
  key : MatterRef
  felling : Observation
  unitsFelled : Nat
  normalUnits : Nat
  excessValueCents : Nat
  cutAndNormalUseMeasuredComparably : Evidence := .unknown
  excessValueLegallyEstablished : Evidence := .unknown
  deriving Repr

def ExcessFelling.excess (f : ExcessFelling) : Nat := f.unitsFelled - f.normalUnits

def ExcessFelling.basis (f : ExcessFelling) (c : ReturnContext) : Guard :=
  let ending := c.ended excessSource
  if !ending.established then ending
  else .all [ending,
    if f.key == c.link.matter then .top else gap excessSource "Einschlag betrifft genau diese Pachtsache",
    f.felling.seen c.link.lease.asOf "Einschlag durch den Pächter" [excessSource],
    relate f.felling c.endFile.ended Moment.noLaterThan excessSource "Einschlag liegt innerhalb des Pachtverhältnisses vor dessen Ende",
    (match f.felling.when? with
     | some t => c.link.lease.interval.includes t excessSource
     | none => gap excessSource "Pachtzeit umfasst den Zeitpunkt des konkreten Einschlags"),
    fact excessSource "Einschlag und bei ordnungsmäßiger Nutzung zulässige normale Menge sind vergleichbar gemessen"
      f.cutAndNormalUseMeasuredComparably,
    .check s!"Die zulässige normale Nutzung wird um {f.excess} ermittelte Einheiten überschritten" (f.excess > 0)]

def ExcessFelling.valueOwed (f : ExcessFelling) (c : ReturnContext) : Guard := .all [f.basis c,
  fact excessSource "Der Wert gerade der über die normale Nutzung hinausgehenden Holzmenge ist ermittelt" f.excessValueLegallyEstablished]

structure AdditionalDamage where
  key : MatterRef
  materialized : Observation
  legallyDistinctCompensableDamage : Evidence := .unknown
  deriving Repr

def AdditionalDamage.assessed (d : AdditionalDamage) (c : ReturnContext) (src : String) : Guard :=
  if d.key != c.link.matter then gap src "Als weitergehend geltend gemachter Schaden ist genau diesem Vorgang zugeordnet"
  else .all [d.materialized.seen c.link.lease.asOf "Der zusätzliche Schaden ist entstanden" [src],
    fact src "Weiterer rechtlich zurechenbarer ersatzfähiger Schaden ist neben der Grundentschädigung festgestellt"
      d.legallyDistinctCompensableDamage]

def ExcessFelling.furtherDamage (f : ExcessFelling) (c : ReturnContext) (d : AdditionalDamage) : Guard := .all [
  f.basis c,d.assessed c timberDamageSource,
  relate f.felling d.materialized Moment.noLaterThan timberDamageSource "Der bezeichnete weitere Schaden trat seit dem konkreten Einschlag ein"]

structure WithheldReturn where
  context : ReturnContext
  through : Observation
  effectiveReturn : Observation
  effectiveReturnTimeLegallyEstablished : Evidence := .unknown
  withholdingThroughoutInterval : Evidence := .unknown
  agreedPachtForThisIntervalCents : Nat
  amountLegallyEstablishedForSameInterval : Evidence := .unknown
  deriving Repr

def WithheldReturn.withheld (w : WithheldReturn) (src : String) : Guard :=
  let ending := w.context.ended src
  if !ending.established then ending
  else .all [ending,
    w.through.seen w.context.link.lease.asOf "Endpunkt der konkret geprüften Zeit der Vorenthaltung" [src],
    relate w.context.endFile.ended w.through strictlyEarlier src "Es liegt ein Zeitraum seit dem rechtlichen Pachtende vor",
    (match w.effectiveReturn with
     | .absent => .top
     | .occurred _ => .all [fact src "Zeitpunkt der tatsächlichen rechtlich erheblichen Rückgabe wurde festgestellt" w.effectiveReturnTimeLegallyEstablished,
         relate w.through w.effectiveReturn Moment.noLaterThan src "Der Entschädigungszeitraum reicht nicht über die endgültige Rückgabe hinaus"]
     | .unknown => gap src "Rechtlich erhebliche Rückgabe oder ihr Fehlen im Zeitraum der Vorenthaltung"
     | .disputed => fact src "Zeitpunkt der tatsächlichen Rückgabe ist streitig" .disputed),
    fact src "Der Pächter hielt die Pachtsache im gesamten geprüften Zeitraum nach Beendigung rechtlich vor"
      w.withholdingThroughoutInterval]

def WithheldReturn.rentCompensation (w : WithheldReturn) : Guard := .all [w.withheld delaySource,
  fact delaySource "Die vereinbarte Pacht als Entschädigung ist für genau diesen Zeitraum bestimmt"
    w.amountLegallyEstablishedForSameInterval]

def WithheldReturn.furtherDamage (w : WithheldReturn) (d : AdditionalDamage) : Guard :=
  let withholding := w.withheld delayDamageSource
  if !withholding.established then withholding
  else .all [withholding,d.assessed w.context delayDamageSource,
    relate w.context.endFile.ended d.materialized Moment.noLaterThan delayDamageSource "Der weitere Schaden liegt zeitlich seit dem Pachtende"]

def returnFindings (r : ReturnReview) (q : RetentionDemand) (t : ThirdUse) : List (Branch String) :=
  let lease := r.context.link.lease
  let emit := fun id label src g => branch "land-pacht-return" id label lease [src] g
  [emit "return-owed" "Der Pächter schuldet nach Beendigung die Rückgabe im Zustand bis dahin fortgesetzter ordnungsmäßiger Bewirtschaftung."
      returnSource r.owed,
   emit "returned-in-proper-condition" "Die konkrete Rückgabe ist erfolgt. Der Zustand entspricht der bis zur Rückgabe gebotenen ordnungsmäßigen Bewirtschaftung."
      returnSource r.inProperCondition,
   emit "retention-excluded" "Der Pächter hat wegen seiner Ansprüche gegen den Verpächter kein Zurückbehaltungsrecht an diesem Grundstück."
      retentionSource (q.excluded r.context),
   emit "third-user-return" "Der Verpächter kann nach Beendigung die Sache auch vom bezeichneten Drittnutzer zurückverlangen."
      thirdSource (t.lessorMayRecover r.context)]

def harvestFindings (e : EarlyEnd) (f : CropReview) (h : HarvestFile) : List (Branch String) :=
  let r := e.context.link.lease
  let valueAmount := match h with | .valued v => v.netCents | _ => 0
  let costAmount := match h with | .seasonallyIndeterminable _ a => a.properManagementCents | _ => 0
  let value := h.valueOwed e f
  let costs := h.costsOwed e f
  [branch "land-pacht-return" "crop-value" (if value.established then s!"Der Verpächter schuldet {valueAmount} Cent Erntewert mit angemessen berücksichtigtem Ernterisiko."
      else "Der Verpächter schuldet den ermittelten Erntewert einschließlich der Bewertung des Ernterisikos.") r [fruitsSource,riskSource] value,
   branch "land-pacht-return" "proper-expenses" (if costs.established then s!"Der Verpächter schuldet {costAmount} Cent ordnungsmäßig aufgewendete Kosten dieser Ernte."
      else "Der Verpächter schuldet die auf diese Ernte bezogenen ordnungsmäßigen Aufwendungen.") r [costSource] costs]

def timberFindings (e : EarlyEnd) (u : UncutTimber) (f : ExcessFelling) (d : AdditionalDamage) : List (Branch String) :=
  let emit := fun id label src g => branch "land-pacht-return" id label e.context.link.lease [src] g
  let uncut := u.valueOwed e
  let excess := f.valueOwed e.context
  [emit "planned-uncut-timber" (if uncut.established then s!"Der Verpächter schuldet {u.value.netCents} Cent für das vorgesehene noch nicht eingeschlagene Holz."
      else "Der Verpächter schuldet Wertersatz für das zum Einschlag vorgesehene und noch nicht eingeschlagene Holz.") timberSource uncut,
   emit "overcut-value" (if excess.established then s!"Der Pächter schuldet {f.excessValueCents} Cent für {f.excess} überzählige Einheiten eingeschlagenen Holzes."
      else "Der Pächter schuldet den Wert der über die normale Nutzung hinaus eingeschlagenen Holzmenge.") excessSource excess,
   emit "overcut-further-damage" "Der Verpächter kann den zugeordneten weitergehenden Schaden aus dem Einschlag geltend machen."
      timberDamageSource (f.furtherDamage e.context d)]

def delayFindings (w : WithheldReturn) (d : AdditionalDamage) : List (Branch String) :=
  let r := w.context.link.lease
  let compensation := w.rentCompensation
  [branch "land-pacht-return" "agreed-pacht-compensation"
      (if compensation.established then s!"Für die Zeit der Vorenthaltung schuldet der Pächter {w.agreedPachtForThisIntervalCents} Cent vereinbarte Pacht als Entschädigung."
       else "Die vereinbarte Pacht ist für die Dauer der Vorenthaltung als Entschädigung geschuldet.")
      r [delaySource] compensation,
   branch "land-pacht-return" "withholding-further-damage" "Der Verpächter kann einen gesondert belegten weiteren Schaden aus der Vorenthaltung geltend machen."
      r [delayDamageSource] (w.furtherDamage d)]

namespace Examples

open PachtContracts.Examples (review parcel)
open LandPachtUseChanges.Examples (link openBy)
open PachtEnding.Examples (civil)

private def r := {review with asOf := civil 2027 11 15,conclusion := .occurred (civil 2025 12 10),interval :=
  {review.interval with begins := .occurred (civil 2026 1 1),ended := some (civil 2027 9 1),statusThrough := civil 2027 11 15}}
private def m := link "Rückgabe, Ernte und Vorenthaltung" r
private def c : ReturnContext := ⟨m,⟨parcel,.occurred (civil 2027 9 1),"Wirksamer Aufhebungsvertrag",.yes⟩⟩
private def returned : ReturnReview := ⟨c,.occurred (civil 2027 10 1),.yes,.yes⟩
private def retention : RetentionDemand := ⟨m.matter,parcel.tenant,parcel.landlord,.yes,.occurred (civil 2027 9 2)⟩
private def providedUse : ThirdUse := ⟨m.matter,parcel.tenant,"Mia",.occurred (civil 2027 2 3),.yes⟩
private def early : EarlyEnd := ⟨c,⟨parcel,r.asOf,(civil 2027 1 1).day,(civil 2027 7 1).day,(civil 2028 1 1).day,.yes⟩⟩
private def berries : CropReview := ⟨m.matter,"Quitten",.yes,.occurred (civil 2027 10 4),.yes⟩
private def valuation : CashValuation := ⟨m.matter,berries.batch,c.endFile.ended,275000,.yes,.yes⟩
private def expenses : AssessedExpenses := ⟨m.matter,berries.batch,65000,55000,.yes⟩
private def uncut : UncutTimber := ⟨m.matter,"Kiefernabschnitt",.yes,.yes,{valuation with subject := "Kiefernabschnitt",netCents := 97000}⟩
private def overcut : ExcessFelling := ⟨m.matter,.occurred (civil 2027 7 1),30,18,96000,.yes,.yes⟩
private def timberDamage : AdditionalDamage := ⟨m.matter,.occurred (civil 2027 8 1),.yes⟩
private def withholding : WithheldReturn := ⟨c,.occurred (civil 2027 10 1),returned.handedBack,.yes,.yes,80000,.yes⟩
private def delayDamage : AdditionalDamage := ⟨m.matter,.occurred (civil 2027 9 20),.yes⟩

private def inconsistentEnd : ReturnContext := {c with endFile.ended := .occurred (civil 2027 8 1)}
private def inconsistentWithholding : WithheldReturn := {withholding with
  context := inconsistentEnd
  through := .occurred (civil 2027 8 20)}

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem returnDutyConditionAndThirdPartyAreIndependentOfTenantRetentionClaim :
    returned.owed.established = true ∧ returned.inProperCondition.established = true ∧
    {returned with conditionMatchesOngoingProperCare := .no}.inProperCondition.established false = true ∧
    (retention.excluded c).established = true ∧ ({retention with debtorOfOwnClaim := "Andere Person"}.excluded c).established false = true ∧
    (providedUse.lessorMayRecover c).established = true ∧
    ({providedUse with tenantGrantedUseOfSameProperty := .no}.lessorMayRecover c).established false = true ∧
    {returned with context := ⟨m,{c.endFile with definitiveTakingContinuationsIntoAccount := .no}⟩}.owed.established false = true := by decide

theorem fruitsRequireEarlyEndProperHarvestDateAndRiskOrProvedSeasonalIndeterminacy :
    (HarvestFile.valued valuation |>.valueOwed early berries).established = true ∧
    (HarvestFile.valued valuation |>.costsOwed early berries).established false = true ∧
    (HarvestFile.valued {valuation with valuesAtEarlyEnd := returned.handedBack} |>.valueOwed early berries).established false = true ∧
    openBy (HarvestFile.valued {valuation with valuesAtEarlyEnd := returned.handedBack} |>.costsOwed early berries) = true ∧
    (HarvestFile.seasonallyIndeterminable .yes expenses |>.costsOwed early berries).established = true ∧
    (HarvestFile.seasonallyIndeterminable .yes expenses |>.valueOwed early berries).established false = true ∧
    (HarvestFile.seasonallyIndeterminable .no expenses |>.costsOwed early berries).established false = true ∧
    (HarvestFile.valued {valuation with harvestRiskAdequatelyConsidered := .no} |>.valueOwed early berries).established false = true ∧
    (HarvestFile.valued valuation |>.valueOwed early {berries with properTimeToSeparate := .occurred (civil 2028 1 1)}).established false = true := by decide

theorem plannedUncutTimberAndExcessCuttingUseDifferentAssessments :
    (uncut.valueOwed early).established = true ∧
    ({uncut with selectedForFelling := .no}.valueOwed early).established false = true ∧
    (overcut.valueOwed c).established = true ∧ overcut.excess = 12 ∧
    ({overcut with unitsFelled := overcut.normalUnits}.valueOwed c).established false = true ∧
    (overcut.furtherDamage c timberDamage).established = true ∧
    ({overcut with excessValueLegallyEstablished := .unknown}.furtherDamage c timberDamage).established = true := by decide

theorem agreedPachtCompensationStopsAtReturnAndFurtherDamageIsIndependent :
    withholding.rentCompensation.established = true ∧
    {withholding with through := .occurred (civil 2027 10 2)}.rentCompensation.established false = true ∧
    {withholding with withholdingThroughoutInterval := .no}.rentCompensation.established false = true ∧
    openBy {withholding with amountLegallyEstablishedForSameInterval := .unknown}.rentCompensation = true ∧
    ({withholding with amountLegallyEstablishedForSameInterval := .unknown}.furtherDamage delayDamage).established = true ∧
    (withholding.furtherDamage {delayDamage with legallyDistinctCompensableDamage := .no}).established false = true := by decide

theorem contraryPachtEndRecordsLeaveReturnHarvestAndWithholdingDisputed :
    let disputedReturn := {returned with context := inconsistentEnd}
    let earlyInconsistent := {early with context := inconsistentEnd}
    openBy disputedReturn.owed = true ∧ disputedReturn.owed.gaps.any (·.evidence == .disputed) = true ∧
    openBy (providedUse.lessorMayRecover inconsistentEnd) = true ∧
    openBy (HarvestFile.valued valuation |>.valueOwed earlyInconsistent berries) = true ∧
    openBy (HarvestFile.seasonallyIndeterminable .yes expenses |>.costsOwed earlyInconsistent berries) = true ∧
    openBy (uncut.valueOwed earlyInconsistent) = true ∧
    openBy inconsistentWithholding.rentCompensation = true ∧
    inconsistentWithholding.rentCompensation.gaps.any (·.evidence == .disputed) = true ∧
    openBy (inconsistentWithholding.furtherDamage delayDamage) = true := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"LPR-" ++ id,description,findings,r.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  row "RUECKGABE-ORDNUNGSGEMAESS" "Die Pachtsache wird nach rechtlichem Ende in einem Zustand bis dahin fortgesetzter ordnungsmäßiger Bewirtschaftung zurückgegeben. Die Drittüberlassung ist belegt."
    (returnFindings returned retention providedUse),
  row "ZUSTAND-NICHT-ORDNUNGSGEMAESS" "Die Rückgabe ist erfolgt. Der festgestellte Zustand entspricht der ordnungsmäßigen Bewirtschaftung bis zur Rückgabe nicht."
    (returnFindings {returned with conditionMatchesOngoingProperCare := .no} retention providedUse),
  row "FORDERUNG-GEGEN-FREMDE-PERSON" "Der Pächter stützt Zurückbehaltung auf eine Forderung gegen eine außenstehende Person."
    (returnFindings returned {retention with debtorOfOwnClaim := "Andere Person"} {providedUse with tenantGrantedUseOfSameProperty := .no}),
  row "FRUECHTE-MIT-ERNTERISIKO" "Die Quitten sind bei vorzeitigem Pachtende ungetrennt. Der ermittelte Wert berücksichtigt das Ernteausfallrisiko."
    (harvestFindings early berries (.valued valuation)),
  row "NIEMALS-VOR-JAHRESENDE-MASSGEBLICH" "Die ordnungsmäßige Trennung läge erst nach Ablauf des endenden Pachtjahrs."
    (harvestFindings early {berries with properTimeToSeparate := .occurred (civil 2028 1 1)} (.valued valuation)),
  row "BEWERTUNG-ZUM-RUECKGABETAG" "Die vorgelegte Bewertung betrifft den späteren Rückgabetag. Ob der Erntewert bei Beendigung ermittelbar war, bleibt offen."
    (harvestFindings early berries (.valued {valuation with valuesAtEarlyEnd := returned.handedBack})),
  row "ERNTERISIKO-UEBERGANGEN" "Der angesetzte Nettowert hat das relevante Ernterisiko nicht angemessen berücksichtigt."
    (harvestFindings early berries (.valued {valuation with harvestRiskAdequatelyConsidered := .no})),
  row "JAHRESZEITLICH-WERT-NICHT-ERMITTELBAR" "Die wertbestimmenden Eigenschaften der Quitten sind jahreszeitlich noch unbekannt. Die ordnungsmäßigen Aufwendungen stehen fest."
    (harvestFindings early berries (.seasonallyIndeterminable .yes expenses)),
  row "KOSTENGRUND-NICHT-JAHRESZEITLICH" "Die fehlenden Informationen beruhen nach Feststellung nicht auf der Jahreszeit."
    (harvestFindings early berries (.seasonallyIndeterminable .no expenses)),
  row "HOLZ-GEPLANT-UND-UEBERNUTZT" "Ein bezeichneter Holzbestand war zum Einschlag vorgesehen. An einer anderen konkret bewerteten Stelle ist die normale Nutzung überschritten."
    (timberFindings early uncut overcut timberDamage),
  row "HOLZ-NICHT-GEPLANT-UND-KEIN-MEHR-EINSCHLAG" "Für den vorhandenen Bestand fehlt der Einschlagsplan. Die gefällte Menge entspricht exakt der normalen Nutzung."
    (timberFindings early {uncut with selectedForFelling := .no} {overcut with unitsFelled := overcut.normalUnits} timberDamage),
  row "VORENTHALTUNG-BIS-RUECKGABE" "Der Pächter hält die Pachtsache nach Beendigung bis zum erfassten Rückgabetag vor. Vereinbarte Pacht und weiterer Schaden sind festgestellt."
    (delayFindings withholding delayDamage),
  row "WERTUNGSZEITRAUM-NACH-RUECKGABE" "Der geltend gemachte Zeitraum erstreckt sich über die bestätigte Rückgabe hinaus."
    (delayFindings {withholding with through := .occurred (civil 2027 10 2)} delayDamage),
  row "RECHTLICHES-PACHTENDE-STREITIG" "Die Pachtakte und der Beendigungsnachweis geben unterschiedliche Enddaten an. Rückgabepflichten, Bewirtschaftungsausgleich und Vorenthaltungsentschädigung bleiben für die widersprüchlichen Akten offen."
    (returnFindings {returned with context := inconsistentEnd} retention providedUse ++
      harvestFindings {early with context := inconsistentEnd} berries (.valued valuation) ++
      delayFindings inconsistentWithholding delayDamage),
  row "WEITERER-SCHADEN-UNABHAENGIG" "Der selbständige weitere Schaden ist belegt. Die Höhe der vereinbarten Pacht für den Zeitraum steht noch aus."
    (delayFindings {withholding with amountLegallyEstablishedForSameInterval := .unknown} delayDamage)]

end Examples

def package : Package := ⟨"land-pacht-return","Rückgabe, Ernte und Vorenthaltung nach §§ 596–597 BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtReturn
