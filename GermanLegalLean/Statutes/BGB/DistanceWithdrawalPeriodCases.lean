import GermanLegalLean.Statutes.BGB.DistanceWithdrawalPeriod
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.DistanceWithdrawalPeriodCases

open DistanceWithdrawalPeriod
open AvoidanceGrounds (Moment)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open PerformanceBreach (Occurrence)
open ConsumerWithdrawalBasics (Notice)
open Std.Time

set_option maxRecDepth 16000
set_option maxHeartbeats 35000000

def moment (month : Month.Ordinal) (day : Day.Ordinal) (second : Fin 86400 := 0) (year : Int := 2035) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,second⟩
def tick (month : Month.Ordinal) (day : Day.Ordinal) (second : Fin 86400 := 0) (year : Int := 2035) : Tick :=
  ((moment month day second year).tick?).getD 0
def event (name : String) (day : Day.Ordinal) : Occurrence := ⟨name,tick 4 day,.yes⟩
def dated (stamp : Moment) (name : String) : DatedOccurrence := ⟨⟨name,stamp.tick?.getD 0,.yes⟩,stamp,.yes⟩
def assessor := tick 6 1 0 2036
def shopper := "M. Lind"
def trader := "Alster Onlinewerkstatt"
def contract (name : String) : ConsumerContractScope.Contract :=
  ⟨name,shopper,trader,tick 4 4,.yes,.yes,.given .yes,.given .yes,.yes⟩
def sales : ConsumerContractScope.SalesHistory := {
  faceAtConclusion := ⟨none,.yes⟩
  distanceAtConclusion := ⟨some ⟨event "Vertrag online abgeschlossen" 4,.business,.digitalServiceDDG,.yes⟩,.yes⟩
  consumerOffer := ⟨none,.yes⟩
  precedingApproach := ⟨none,.yes⟩
  trip := ⟨none,.yes⟩
  negotiations := [⟨event "Verhandlungen per E-Mail" 2,.business,.email,.yes⟩]
  negotiationsExhaustive := .yes
  organisedDistanceSalesOrService := .yes }
def scopeFor (name : String) (finance : ConsumerContractScope.FinanceKind := .outside) : Scope :=
  ⟨⟨contract name,assessor,event (name ++ " Antrag") 3,.yes⟩,sales,
    .separatelyAssessed ⟨name,shopper,trader,"§ 312g Abs. 1 BGB",assessor,.yes⟩,.yes,finance,
    dated (moment 4 4) (name ++ " rechtlich geschlossen")⟩

def goods := scopeFor "Küchengeräte G-78"
def finance := scopeFor "Online-Finanzanlage S-68" .investment

def receipt (position : String) (day : Day.Ordinal) (recipient : GoodsReceiptBy := .consumer shopper) : GoodsReceipt :=
  ⟨goods.withdrawal.contract.id,position,dated (moment 4 day) (position ++ " erhalten"),recipient,.yes⟩
def single : ShipmentFile := ⟨["Behälter X1"],[receipt "Behälter X1" 8],.yes⟩
def separated : ShipmentFile :=
  ⟨["Behälter X1","Siebeinsatz Y4"],
    [receipt "Behälter X1" 8,receipt "Siebeinsatz Y4" 12 (.designee "E. Hoff" .yes .no)],.yes⟩
def parts : ShipmentFile :=
  ⟨["Erste Kiste","Zweite Kiste"],[receipt "Erste Kiste" 10,receipt "Zweite Kiste" 20],.yes⟩
def laterCarrier : ShipmentFile :=
  {separated with qualifiedReceipts := [receipt "Behälter X1" 8,receipt "Siebeinsatz Y4" 12 (.designee "E. Hoff" .yes .yes)]}
def underdelivered : ShipmentFile := {separated with qualifiedReceipts := [receipt "Behälter X1" 8]}
def disputedReceipt : ShipmentFile :=
  {separated with qualifiedReceipts := [receipt "Behälter X1" 8,
    {receipt "Siebeinsatz Y4" 12 with receipt.occurrence.name := "Behälter X1 erhalten"}]}
def document (c : Scope) (name : String) (date : Moment) : DocumentHistory :=
  .first ⟨c.withdrawal.contract.id,shopper,.yes,.yes,dated date name⟩
def verifiedMissing (c : Scope) : DocumentHistory :=
  .absentThrough c.withdrawal.contract.id c.withdrawal.contract.customer c.withdrawal.asOf .yes
def adviceGood : Disclosures :=
  {withdrawalInformation := document goods "Passende Unterrichtung" (moment 4 11)}
def clock : Clock := ⟨goods,.ordinaryGoods single .yes,adviceGood,.other,.other,[]⟩
def missingGoodsAdvice : Clock := {clock with disclosures.withdrawalInformation := verifiedMissing goods}
def tooLateAdvice : Clock := {clock with
  disclosures.withdrawalInformation := document goods "Unterrichtung weit nach Höchstfrist" (moment 5 1 0 2036)}
def nearlyExpired : Clock := {clock with
  disclosures.withdrawalInformation := document goods "Unterrichtung kurz vor gesetzlicher Höchstfrist" (moment 4 14 0 2036)}
def financeFile : Disclosures := {
  financialInformation := document finance "Vollständige Informationen Art. 246b § 2" (moment 4 10)
  financialContractAndTerms := document finance "Vertragsbestimmungen mit AGB" (moment 4 16)
  financialWithdrawalInformation := document finance "Belehrung nach Art. 246b § 1 Abs. 1 Nr. 16" (moment 4 10) }
def financialClock : Clock := ⟨finance,.residual .yes,financeFile,.other,.other,[]⟩
def noFinancialLimit : Clock :=
  {financialClock with disclosures.financialWithdrawalInformation := verifiedMissing finance}
def aliasedFinancialTerms := document finance "Vollständige Informationen Art. 246b § 2" (moment 4 16)
def aliasedFinanceFile : Clock := {financialClock with disclosures.financialContractAndTerms := aliasedFinancialTerms}
def adviceAfterLimit : DocumentHistory :=
  document finance "Erste passende Auskunft über Widerrufsrecht" (moment 5 1 0 2036)
def correctedFinancialInformationLate : Clock := {financialClock with
  disclosures.financialWithdrawalInformation := adviceAfterLimit
  disclosures.financialInformation := document finance "Erste vollständige Unterrichtung nach Höchstdatum" (moment 5 1 0 2036)}
def openG (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def form : WebsiteOffer :=
  ⟨goods.withdrawal.contract.id,trader,"Freiwilliges Formular G78",event "Widerrufsformular freigeschaltet" 4,.yes,.yes,.legalSample .yes⟩
def withdrawalId := "Widerruf G-78"
def statement : Notice :=
  ⟨goods.withdrawal.contract.id,goods.withdrawal.originalDeclaration.name,event withdrawalId 14,shopper,trader,.yes,.no,
    some (.assessed ⟨withdrawalId,trader,⟨tick 4 14,tick 4 15,.yes,.yes⟩,.yes⟩),
    some ⟨withdrawalId,shopper,trader,event "Website übersendet Widerruf" 14⟩⟩
def online : WebsiteUse := ⟨form.interfaceId,withdrawalId,.yes⟩
def medium : Form.DeclarationFacts := {
  declarationOnMedium := .yes, personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes,
  unchangedReproduction := .yes }
def acknowledgement : WebsiteConfirmation :=
  ⟨withdrawalId,shopper,trader,event "Eingangsbestätigung gesandt" 15,medium,.yes,.yes⟩

theorem optional_website_acknowledgement_follows_proved_linked_use :
    (form.qualifies goods.withdrawal).established ∧
    ({form with form := .otherClear .yes}.qualifies goods.withdrawal).established ∧
    ({form with form := .otherClear .no}.qualifies goods.withdrawal).established false ∧
    (online.confirmationOwed form (.direct goods) goods.withdrawal statement).established ∧
    (acknowledgement.complies online form (.direct goods) goods.withdrawal statement).established ∧
    ({acknowledgement with durable.unchangedReproduction := .no}.complies online form (.direct goods)
      goods.withdrawal statement).established false ∧
    openG (acknowledgement.complies online form (.direct goods) goods.withdrawal {statement with delivery := none}) ∧
    ({online with sentThroughThatForm := .no}.confirmationOwed form (.direct goods) goods.withdrawal statement).established false :=
  by decide +kernel

theorem goods_anchors_use_distinct_sequences_and_exclude_carrier_receipt :
    (((SubjectKind.ordinaryGoods single .yes).anchor goods).2.bind Moment.tick?) = some (tick 4 8) ∧
    (((SubjectKind.separatelyDeliveredGoods separated .yes).anchor goods).2.bind Moment.tick?) = some (tick 4 12) ∧
    (((SubjectKind.consignmentParts parts .yes).anchor goods).2.bind Moment.tick?) = some (tick 4 20) ∧
    (((SubjectKind.periodicGoods separated .yes).anchor goods).2.bind Moment.tick?) = some (tick 4 8) ∧
    ((SubjectKind.separatelyDeliveredGoods laterCarrier .yes).anchor goods).2.isNone ∧
    openG ((SubjectKind.separatelyDeliveredGoods underdelivered .yes).anchor goods).1 ∧
    disputed ((SubjectKind.separatelyDeliveredGoods disputedReceipt .yes).anchor goods).1 := by decide +kernel

theorem specified_utilities_and_nonphysical_digital_contents_use_conclusion :
    (((SubjectKind.utility .water .yes).anchor goods).2.bind Moment.tick?) = some (tick 4 4) ∧
    ((SubjectKind.utility .electricity .no).anchor goods).1.established false ∧
    (((SubjectKind.utility .districtHeat .yes).anchor goods).2.bind Moment.tick?) = some (tick 4 4) ∧
    (((SubjectKind.utility .digitalContentOffTangibleMedium .yes).anchor goods).2.bind Moment.tick?) = some (tick 4 4) ∧
    openG ((SubjectKind.utility .gas .unknown).anchor goods).1 := by decide +kernel

theorem ordinary_and_financial_information_change_the_clock_independently_of_the_anchor :
    (clock.ordinaryPeriodStart.2.bind Moment.tick?) = some (tick 4 11) ∧
    clock.regularLast.2 = some (tick 4 25 86399) ∧
    missingGoodsAdvice.ordinaryPeriodStart.2.isNone ∧
    (financialClock.ordinaryPeriodStart.2.bind Moment.tick?) = some (tick 4 16) ∧
    financialClock.regularLast.2 = some (tick 4 30 86399) ∧
    ({financialClock with disclosures.financialContractAndTerms := verifiedMissing finance}.ordinaryPeriodStart.1).established false ∧
    openG {financialClock with disclosures.financialInformation := .unknown}.ordinaryPeriodStart.1 :=
  by decide +kernel

theorem absolute_ceiling_does_not_start_new_period_after_too_late_information :
    missingGoodsAdvice.absoluteLast.2 = some (tick 4 22 86399 2036) ∧
    (missingGoodsAdvice.expiredAbsolutely (tick 4 22 86399 2036)).established false ∧
    (missingGoodsAdvice.expiredAbsolutely (tick 4 23 0 2036)).established ∧
    tooLateAdvice.candidateStart.2.isSome ∧
    tooLateAdvice.ordinaryPeriodStart.1.established false ∧
    clock.lastFromBothBounds.2 = some (tick 4 25 86399) ∧
    nearlyExpired.regularLast.2 = some (tick 4 28 86399 2036) ∧
    nearlyExpired.lastFromBothBounds.2 = some (tick 4 22 86399 2036) ∧
    financialClock.absoluteLast.2 = some (tick 4 18 86399 2036) ∧
    noFinancialLimit.absoluteLast.2 = none ∧
    (noFinancialLimit.disclosures.exceptionToFinancialExpiry finance).established ∧
    noFinancialLimit.lastFromBothBounds.2 = some (tick 4 30 86399) ∧
    openG {financialClock with disclosures.financialWithdrawalInformation := .unknown}.absoluteLast.1 := by decide +kernel

theorem financial_receipt_evidence_and_absolute_bound_do_not_create_an_earlier_effect :
    disputed aliasedFinanceFile.ordinaryPeriodStart.1 ∧
    aliasedFinanceFile.ordinaryPeriodStart.2.isNone ∧
    openG correctedFinancialInformationLate.absoluteLast.1 ∧
    (correctedFinancialInformationLate.expiredAbsolutely (tick 4 23 0 2036)).established false ∧
    openG (correctedFinancialInformationLate.expiredAbsolutely (tick 5 3 0 2036)) ∧
    ({clock with extinctionPurpose := .unknown}.absoluteLast.2).isNone ∧
    ({clock with extinctionPurpose := .unknown}.expiredAbsolutely (tick 3 1 0 2036)).established false :=
  by decide +kernel

private def branch (name source meaning : String) (s : Scope) (g : Guard) (time : Option Tick := none) : Branch String :=
  ⟨name,[source],s.withdrawal.contract.id,meaning,g,if g.established then time else none⟩

private def standard (id description : String) (c : Clock) (source : String) : PackageCase :=
  let (base,anchorTime) := c.kind.anchor c.scope
  let (starts,beginning) := c.ordinaryPeriodStart
  let (regular,regularEnd) := c.regularLast
  let (maximum,last) := c.absoluteLast
  let (actual,effectiveLast) := c.lastFromBothBounds
  let declaredSource := if c.scope.finance.guard.established then financialAdviceSource else ordinaryAdviceSource
  ⟨"356-" ++ id,description,[
    branch "base-anchor" source "Der gesetzliche Grundanker nach Absatz 2 oder § 355 Abs. 2 Satz 2 ist für diesen Vertrag bestimmt."
      c.scope base (anchorTime.bind Moment.tick?),
    branch "ordinary-information" ordinaryAdviceSource "Die einschlägige Unterrichtung nach Art. 246a EGBGB ist erhalten."
      c.scope (.all [.deny c.scope.finance.guard,(c.disclosures.ordinary c.scope).1]),
    branch "financial-terms-and-information" financialAdviceSource "Vertragsbedingungen einschließlich AGB und Unterrichtung nach Art. 246b EGBGB liegen vor."
      c.scope (.all [c.scope.finance.guard,(c.disclosures.financial c.scope).1]),
    branch "first-effective-start" declaredSource "Die einschlägige Unterrichtung und der Grundanker lassen die reguläre Frist beginnen."
      c.scope starts (beginning.bind Moment.tick?),
    branch "regular-period-last-instant" ConsumerWithdrawalBasics.durationSource "Endtermin der Vierzehntagesfrist vor Berücksichtigung einer etwaigen Höchstgrenze."
      c.scope regular regularEnd,
    branch "absolute-period-last-instant" longStopSource "Die äußerste gesetzliche Fristgrenze ist kalendarisch bestimmt."
      c.scope maximum last,
    branch "period-end-by-comparison" longStopSource
      "Der frühere der beiden Endpunkte gilt. Bei belegter Ausnahme von der Höchstgrenze bleibt der reguläre Termin maßgeblich."
      c.scope actual effectiveLast,
    branch "financial-no-absolute-limit" financialExceptionSource "Mangels festgestellter ordnungsgemäßer Widerrufsbelehrung entfällt bei diesem Finanzdienstleistungsvertrag die Höchstfrist."
      c.scope (c.disclosures.exceptionToFinancialExpiry c.scope)
  ],some c.scope.withdrawal.asOf,[],[]⟩

private def webCase (id description : String) (offer : WebsiteOffer) (a : WebsiteConfirmation)
    (use : WebsiteUse) : PackageCase := ⟨"356-" ++ id,description,[
  branch "permitted-website-option" websiteSource "Der angebotene freiwillige Übermittlungsweg entspricht dem gesetzlichen Weg."
    goods (.all [goods.bound websiteSource,offer.qualifies goods.withdrawal]),
  branch "website-receipt-confirmation-owed" acknowledgeSource "Nach tatsächlicher Benutzung ist unverzügliche Bestätigung auf dauerhaftem Datenträger geschuldet."
    goods (use.confirmationOwed offer (.direct goods) goods.withdrawal statement),
  branch "website-receipt-confirmation-compliant" acknowledgeSource "Der erfasste Zugang ist nach der Übermittlung unverzüglich auf dauerhaftem Datenträger bestätigt."
    goods (a.complies use offer (.direct goods) goods.withdrawal statement)
  ],some goods.withdrawal.asOf,[],[]⟩

def cases : List PackageCase := [
  standard "GOODS" "Die Ware erreicht den Verbraucher am 8. April. Die wirksame Unterrichtung erfolgt am 11. April." clock goodsSource,
  standard "SPLIT-DELIVERY" "Aus einheitlicher Bestellung kommen zwei getrennte Lieferungen. Die letzte empfängt ein benannter Dritter, der kein Frachtführer ist."
    {clock with kind := .separatelyDeliveredGoods separated .yes} splitSource,
  standard "CARRIER-DOES-NOT-COUNT" "Das letzte Paket hat die als Dritten benannte Person nur als Frachtführer erlangt."
    {clock with kind := .separatelyDeliveredGoods laterCarrier .yes} splitSource,
  standard "STILL-MISSING-SECOND-DELIVERY" "Aus einer einheitlichen Bestellung ist erst die erste von zwei Lieferpositionen empfangen."
    {clock with kind := .separatelyDeliveredGoods underdelivered .yes} splitSource,
  standard "UNRESOLVED-RECEIPT-ID" "Die für verschiedene Empfangsdaten behaupteten Belege benutzen dieselbe Ereigniskennung."
    {clock with kind := .separatelyDeliveredGoods disputedReceipt .yes} splitSource,
  standard "LAST-PART" "Der Verbraucher erhält die Ware in Teilen. Der letzte Teil wird am 20. April empfangen."
    {clock with kind := .consignmentParts parts .yes} partsSource,
  standard "REGULAR-FIRST-GOOD" "Die erste erfasste Lieferung bestimmt die Fristbeziehung bei regelmäßiger Lieferung über den vertraglich belegten Zeitraum."
    {clock with kind := .periodicGoods separated .yes} periodicSource,
  standard "UNMETERED-WATER" "Der Vertrag betrifft Wasserlieferung ohne begrenztes Volumen oder festgelegte Menge."
    {clock with kind := .utility .water .yes} contractSource,
  standard "ELECTRICITY-OUTSIDE-NUMBER-2" "Die Stromlieferung gehört nach bestätigter Prüfung zu einem Angebot in bestimmter Menge."
    {clock with kind := .utility .electricity .no} contractSource,
  standard "NO-REGULAR-START-UNTIL-ADVICE" "Die vorgeschriebene Unterrichtung fehlt bis zur Bewertung. Die kalendarische Höchstfrist ist unabhängig geprüft."
    missingGoodsAdvice goodsSource,
  standard "LATE-INFORMATION-PAST-LONG-STOP" "Vollständige Unterrichtung erfolgt erst im Folgejahr nach dem festgestellten Höchsttermin."
    tooLateAdvice goodsSource,
  standard "LONG-STOP-BEFORE-ORDINARY-END" "Die Unterrichtung erfolgt kurz vor der Höchstfrist. Der rechnerische Vierzehn-Tages-Zeitraum reicht über die Höchstfrist hinaus."
    nearlyExpired goodsSource,
  standard "FINANCIAL-ADVICE-AND-TERMS" "Der Verbraucher erhielt die Finanzinformation und danach Vertragsbedingungen einschließlich AGB."
    financialClock ConsumerWithdrawalBasics.startSource,
  standard "FINANCIAL-TERMS-UNPROVEN" "Ob die Vertragsbedingungen vollständig mitgeteilt wurden, bleibt offen."
    {financialClock with disclosures.financialContractAndTerms := .unknown} ConsumerWithdrawalBasics.startSource,
  standard "FINANCIAL-CONFLICTING-DELIVERY" "Unterrichtung und Vertragsbedingungen verwenden dieselbe Empfangskennung für zwei verschiedene Zeitpunkte."
    aliasedFinanceFile ConsumerWithdrawalBasics.startSource,
  standard "FINANCIAL-NO-ABSOLUTE-LIMIT" "Die Unterrichtung nach Art. 246b § 1 Abs. 1 Nr. 16 fehlt nach vollständiger Prüfung."
    noFinancialLimit ConsumerWithdrawalBasics.startSource,
  standard "FINANCIAL-WITHDRAWAL-ADVICE-OPEN" "Ob die für die Höchstfrist maßgebliche Finanzbelehrung vorliegt, bleibt offen."
    {financialClock with disclosures.financialWithdrawalInformation := .unknown} ConsumerWithdrawalBasics.startSource,
  standard "FINANCIAL-FIRST-ADVICE-AFTER-ORDINARY-CEILING" "Die erste einschlägige Belehrung geht erst nach dem rechnerischen Höchsttag zu. Die Rechtswirkung ist offen."
    correctedFinancialInformationLate ConsumerWithdrawalBasics.startSource,
  webCase "WEBSITE-USED" "Das freiwillige Muster wird nachweislich benutzt. Der festgestellte Zugang wird unverzüglich in speicherbarer Form bestätigt."
    form acknowledgement online,
  webCase "WEBSITE-WRONG-FORM" "Das Formular ist kein gesetzliches Muster und ermöglicht nach Feststellung keine eindeutige Erklärung."
    {form with form := .otherClear .no} acknowledgement online,
  webCase "WEBSITE-NOT-USED" "Der Verbraucher hat das angebotene Online-Formular für seinen Widerruf nicht benutzt."
    form acknowledgement {online with sentThroughThatForm := .no},
  webCase "WEBSITE-TRANSIENT-ACK" "Die Bestätigung ist nur flüchtig und kann nicht unverändert gespeichert und wiedergegeben werden."
    form {acknowledgement with durable.unchangedReproduction := .no} online
]

end GermanLegalLean.BGB.DistanceWithdrawalPeriodCases
