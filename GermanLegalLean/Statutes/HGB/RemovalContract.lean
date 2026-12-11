import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.RemovalContract

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

-- § 451
abbrev removalSource := "hgb.451.1.1.freight-contract-for-removal-goods"
abbrev generalRulesSource := "hgb.451.1.2.first-subsection-applies-unless-special-rules-or-conventions-differ"
-- § 451a
abbrev dismantleSource := "hgb.451a.1.1.duties-cover-dismantling-assembly-loading-and-unloading"
abbrev ancillarySource := "hgb.451a.2.1.consumer-sender-other-removal-services-are-owed"
-- § 451b
abbrev noWaybillSource := "hgb.451b.1.1.sender-need-not-issue-a-waybill"
abbrev dangerGeneralSource := "hgb.451b.2.1.consumer-need-only-inform-generally-and-without-form"
abbrev dangerCarrierSource := "hgb.451b.2.2.carrier-informs-consumer-of-the-duty"
abbrev customsSource := "hgb.451b.3.1.carrier-informs-consumer-of-customs-and-administrative-rules"
abbrev noCheckSource := "hgb.451b.3.2.carrier-need-not-check-documents"
-- § 451d
abbrev exemptionSource := "hgb.451d.1.1.carrier-is-exempt-for-listed-dangers"
abbrev preciousSource := "hgb.451d.1.nr1.precious-goods-money-and-securities"
abbrev packingSource := "hgb.451d.1.nr2.insufficient-packing-or-marking-by-sender"
abbrev senderHandlingSource := "hgb.451d.1.nr3.handling-loading-or-unloading-by-sender"
abbrev containerSource := "hgb.451d.1.nr4.goods-in-containers-not-packed-by-carrier"
abbrev oversizeSource := "hgb.451d.1.nr5.oversize-goods-after-warning-and-insistence"
abbrev livingSource := "hgb.451d.1.nr6.living-animals-and-plants"
abbrev naturalSource := "hgb.451d.1.nr7.natural-or-defective-nature-of-goods"
abbrev presumptionSource := "hgb.451d.2.1.damage-from-a-listed-danger-is-presumed"
abbrev measuresSource := "hgb.451d.3.1.reliance-needs-all-measures-and-special-instructions"
-- § 451e
abbrev capSource := "hgb.451e.1.liability-capped-at-620-euro-per-cubic-metre"
-- § 451f
abbrev expirySource := "hgb.451f.1.claims-expire-without-timely-notice"
abbrev visibleSource := "hgb.451f.nr1.visible-damage-notice-by-the-day-after-delivery"
abbrev hiddenSource := "hgb.451f.nr2.hidden-damage-notice-within-fourteen-days"
-- § 451g
abbrev infoLiabilitySource := "hgb.451g.1.nr1.no-reliance-without-information-on-liability-at-contract"
abbrev infoNoticeSource := "hgb.451g.1.nr2.no-reliance-on-451f-without-information-on-notice"
abbrev highlightSource := "hgb.451g.2.1.information-must-be-highlighted"
-- § 451h
abbrev consumerBarSource := "hgb.451h.1.1.consumer-sender-never-to-his-detriment"
abbrev negotiationSource := "hgb.451h.2.1.deviation-only-by-individually-negotiated-agreement"
abbrev standardCapSource := "hgb.451h.2.2.standard-terms-may-change-the-cap-with-notice"
abbrev senderLimitSource := "hgb.451h.2.3.standard-terms-may-limit-the-senders-liability"
abbrev foreignLawSource := "hgb.451h.3.1.paragraphs-1-and-2-apply-despite-foreign-law-if-both-places-domestic"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

structure Removal where
  subject : String
  atTime : Moment
  -- § 451
  freightContract : Evidence := .unknown
  removalGoods : Evidence := .unknown
  conventionOverrides : Evidence := .unknown
  consumer : Evidence := .unknown
  -- § 451b
  dangerous : Evidence := .unknown
  notifiedInGeneral : Evidence := .unknown
  -- § 451d
  precious : Evidence := .unknown
  insufficientPacking : Evidence := .unknown
  senderHandled : Evidence := .unknown
  inContainer : Evidence := .unknown
  packedByCarrier : Evidence := .unknown
  oversize : Evidence := .unknown
  warned : Evidence := .unknown
  insisted : Evidence := .unknown
  living : Evidence := .unknown
  naturalDefect : Evidence := .unknown
  damageOccurred : Evidence := .unknown
  causeProven : Evidence := .unknown
  couldResult : Evidence := .unknown
  rebutted : Evidence := .unknown
  measuresTaken : Evidence := .unknown
  instructionsFollowed : Evidence := .unknown
  -- § 451e: Laderaum in Hundertstel Kubikmeter, Schaden und Beträge in Cent
  cargoCentiM3 : Nat := 0
  damageCents : Nat := 0
  qualifiedFault : Evidence := .unknown
  -- § 451f
  visible : Evidence := .unknown
  daysSinceDelivery : Nat := 0
  noticeDay : Option Nat := none
  -- § 451g
  informedLiability : Evidence := .unknown
  hintedOptions : Evidence := .unknown
  highlighted : Evidence := .unknown
  relyingCarrier : Evidence := .unknown
  receiverInformed : Evidence := .unknown
  -- § 451h
  deviates : Evidence := .unknown
  negotiated : Evidence := .unknown
  toDetriment : Evidence := .unknown
  standardTerms : Evidence := .unknown
  limitsCarrierAmount : Evidence := .unknown
  agreedCapCents : Nat := 0
  noticeOfDeviation : Evidence := .unknown
  limitsSender : Evidence := .unknown
  foreignLaw : Evidence := .unknown
  pickupDomestic : Evidence := .unknown
  deliveryDomestic : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Removal.scope (a : Removal) (source : String) : Guard := .all [
  .check "Der Fall ist bezeichnet" (!a.subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

/-! ### § 451: Umzugsvertrag -/

def Removal.applies (a : Removal) (source : String) : Guard := .all [
  a.scope source,
  .fact "Ein Frachtvertrag liegt vor" a.freightContract [source],
  .fact "Der Frachtvertrag hat die Beförderung von Umzugsgut zum Gegenstand" a.removalGoods [source]]

def Removal.generalRules (a : Removal) : Guard := .all [
  a.applies generalRulesSource,
  .deny (.fact "Ein anzuwendendes internationales Übereinkommen bestimmt etwas anderes" a.conventionOverrides [generalRulesSource])]

/-! ### § 451a -/

def Removal.ancillary (a : Removal) : Guard := .all [
  a.applies ancillarySource,
  .fact "Der Absender ist Verbraucher" a.consumer [ancillarySource]]

def Removal.ancillaryNotOwed (a : Removal) : Guard := .all [
  a.applies ancillarySource,
  .deny (.fact "Der Absender ist Verbraucher" a.consumer [ancillarySource])]

/-! ### § 451b -/

def Removal.dangerConsumer (a : Removal) (source : String) : Guard := .all [
  a.applies source,
  .fact "Zum Umzugsgut zählt gefährliches Gut" a.dangerous [source],
  .fact "Der Absender ist Verbraucher" a.consumer [source]]

def Removal.dangerDutyMet (a : Removal) : Guard := .all [
  a.dangerConsumer dangerGeneralSource,
  .fact "Der Absender hat den Frachtführer über die Gefahr allgemein unterrichtet" a.notifiedInGeneral [dangerGeneralSource]]

def Removal.dangerDutyMissed (a : Removal) : Guard := .all [
  a.dangerConsumer dangerGeneralSource,
  .deny (.fact "Der Absender hat den Frachtführer über die Gefahr allgemein unterrichtet" a.notifiedInGeneral [dangerGeneralSource])]

def Removal.dangerBusiness (a : Removal) : Guard := .all [
  a.applies dangerGeneralSource,
  .fact "Zum Umzugsgut zählt gefährliches Gut" a.dangerous [dangerGeneralSource],
  .deny (.fact "Der Absender ist Verbraucher" a.consumer [dangerGeneralSource])]

def Removal.customsInfo (a : Removal) : Guard := .all [
  a.applies customsSource,
  .fact "Der Absender ist Verbraucher" a.consumer [customsSource]]

/-! ### § 451d -/

def Removal.nr1 (a : Removal) : Guard := .all [
  a.applies preciousSource,
  .fact "Edelmetalle, Juwelen, Edelsteine, Geld, Briefmarken, Münzen, Wertpapiere oder Urkunden werden befördert" a.precious [preciousSource]]

def Removal.nr2 (a : Removal) : Guard := .all [
  a.applies packingSource,
  .fact "Verpackung oder Kennzeichnung durch den Absender ist ungenügend" a.insufficientPacking [packingSource]]

def Removal.nr3 (a : Removal) : Guard := .all [
  a.applies senderHandlingSource,
  .fact "Der Absender hat das Gut behandelt, verladen oder entladen" a.senderHandled [senderHandlingSource]]

def Removal.nr4 (a : Removal) : Guard := .all [
  a.applies containerSource,
  .fact "Das Gut wird in Behältern befördert" a.inContainer [containerSource],
  .deny (.fact "Das Gut ist vom Frachtführer verpackt" a.packedByCarrier [containerSource])]

def Removal.nr5 (a : Removal) : Guard := .all [
  a.applies oversizeSource,
  .fact "Größe oder Gewicht des Gutes entsprechen nicht den Raumverhältnissen" a.oversize [oversizeSource],
  .fact "Der Frachtführer hat den Absender vorher auf die Beschädigungsgefahr hingewiesen" a.warned [oversizeSource],
  .fact "Der Absender hat auf der Durchführung bestanden" a.insisted [oversizeSource]]

def Removal.nr6 (a : Removal) : Guard := .all [
  a.applies livingSource,
  .fact "Lebende Tiere oder Pflanzen werden befördert" a.living [livingSource]]

def Removal.nr7 (a : Removal) : Guard := .all [
  a.applies naturalSource,
  .fact "Das Gut hat eine natürliche oder mangelhafte Beschaffenheit, die besonders leicht Schäden verursacht" a.naturalDefect [naturalSource]]

def Removal.danger (a : Removal) : Guard := .any [a.nr1, a.nr2, a.nr3, a.nr4, a.nr5, a.nr6, a.nr7]

/-- Gefahr nach Absatz 1 liegt vor und der Schaden konnte daraus entstehen. -/
def Removal.presumed (a : Removal) : Guard := .all [
  a.applies presumptionSource,
  .any [a.nr1, a.nr2, a.nr3, a.nr4, a.nr5, a.nr6, a.nr7],
  .fact "Ein Schaden ist eingetreten" a.damageOccurred [presumptionSource],
  .fact "Der Schaden konnte nach den Umständen aus dieser Gefahr entstehen" a.couldResult [presumptionSource]]

/-- Ursächlichkeit: bewiesen oder vermutet und nicht widerlegt. -/
def Removal.caused (a : Removal) : Guard := .all [
  a.applies exemptionSource, a.danger,
  .fact "Ein Schaden ist eingetreten" a.damageOccurred [exemptionSource],
  .any [.fact "Der Schaden ist auf die Gefahr zurückzuführen (bewiesen)" a.causeProven [exemptionSource],
        .all [a.presumed, .deny (.fact "Die Vermutung ist widerlegt" a.rebutted [exemptionSource])]]]

def Removal.mayRely (a : Removal) : Guard := .all [
  a.applies measuresSource,
  .fact "Der Frachtführer hat alle ihm obliegenden Maßnahmen getroffen" a.measuresTaken [measuresSource],
  .fact "Der Frachtführer hat besondere Weisungen beachtet" a.instructionsFollowed [measuresSource]]

def Removal.unableToRely (a : Removal) : Guard := .all [
  a.applies measuresSource,
  .deny (.all [.fact "Der Frachtführer hat alle ihm obliegenden Maßnahmen getroffen" a.measuresTaken [measuresSource],
               .fact "Der Frachtführer hat besondere Weisungen beachtet" a.instructionsFollowed [measuresSource]])]

/-! ### § 451g -/

def Removal.informedAtContract (a : Removal) : Guard := .all [
  .fact "Der Frachtführer hat bei Vertragsschluss über die Haftungsbestimmungen unterrichtet" a.informedLiability [infoLiabilitySource],
  .fact "Der Frachtführer hat auf weitergehende Haftung und Versicherung hingewiesen" a.hintedOptions [infoLiabilitySource],
  .fact "Die Unterrichtung ist drucktechnisch deutlich hervorgehoben" a.highlighted [infoLiabilitySource]]

def Removal.consumerCarrier (a : Removal) (source : String) : Guard := .all [
  a.applies source,
  .fact "Der Absender ist Verbraucher" a.consumer [source],
  .fact "Es beruft sich der Frachtführer oder eine in § 428 genannte Person" a.relyingCarrier [source]]

def Removal.noRelianceLiability (a : Removal) : Guard := .all [
  a.consumerCarrier infoLiabilitySource, .deny a.informedAtContract]

def Removal.noRelianceNotice (a : Removal) : Guard := .all [
  a.consumerCarrier infoNoticeSource,
  .deny (.fact "Der Empfänger ist spätestens bei der Ablieferung über Form, Frist und Rechtsfolgen der Schadensanzeige unterrichtet worden"
    a.receiverInformed [infoNoticeSource])]

def Removal.notHighlighted (a : Removal) : Guard := .all [
  a.consumerCarrier highlightSource,
  .fact "Der Frachtführer hat über die Haftungsbestimmungen unterrichtet" a.informedLiability [highlightSource],
  .deny (.fact "Die Unterrichtung ist drucktechnisch deutlich hervorgehoben" a.highlighted [highlightSource])]

/-! ### § 451d Absatz 1 und 3 mit § 451g -/

def Removal.exemption (a : Removal) : Guard := .all [
  a.caused, a.mayRely,
  .check "Der Frachtführer darf sich nach § 451g Nummer 1 auf die Haftungsbefreiung berufen" (!a.noRelianceLiability.established)]

/-! ### § 451e -/

def Removal.capCents (a : Removal) : Nat := 620 * a.cargoCentiM3

def Removal.capLifted (a : Removal) : Guard := .all [
  a.applies infoLiabilitySource,
  .any [a.noRelianceLiability,
        .fact "Der Frachtführer handelte vorsätzlich oder qualifiziert fahrlässig (§ 435)" a.qualifiedFault [infoLiabilitySource]]]

def Removal.cap (a : Removal) : Guard := .all [
  a.applies capSource,
  .check "Die Begrenzung ist nicht nach § 451g Nummer 1 oder § 435 entfallen" (!a.capLifted.established),
  .check "Der Laderaum ist angegeben" (a.cargoCentiM3 > 0)]

/-! ### § 451h -/

def Removal.consumerBar (a : Removal) : Guard := .all [
  a.applies consumerBarSource,
  .fact "Der Absender ist Verbraucher" a.consumer [consumerBarSource],
  .fact "Die Vereinbarung weicht von den Haftungsvorschriften ab" a.deviates [consumerBarSource],
  .fact "Die Abweichung geht zum Nachteil des Absenders" a.toDetriment [consumerBarSource]]

def Removal.deviationNeedsNegotiation (a : Removal) : Guard := .all [
  a.applies negotiationSource,
  .deny (.fact "Der Absender ist Verbraucher" a.consumer [negotiationSource])]

def Removal.deviationEffective (a : Removal) : Guard := .all [
  a.applies negotiationSource,
  .fact "Die Vereinbarung weicht von den Haftungsvorschriften ab" a.deviates [negotiationSource],
  .any [.all [.fact "Der Absender ist Verbraucher" a.consumer [negotiationSource],
              .deny (.fact "Die Abweichung geht zum Nachteil des Absenders" a.toDetriment [negotiationSource])],
        .all [.deny (.fact "Der Absender ist Verbraucher" a.consumer [negotiationSource]),
              .fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.negotiated [negotiationSource]]]]

def Removal.deviationVoid (a : Removal) : Guard := .all [
  a.applies negotiationSource,
  .fact "Die Vereinbarung weicht von den Haftungsvorschriften ab" a.deviates [negotiationSource],
  .deny a.deviationEffective]

def Removal.standardCap (a : Removal) : Guard := .all [
  a.applies standardCapSource,
  .deny (.fact "Der Absender ist Verbraucher" a.consumer [standardCapSource]),
  .fact "Die Begrenzung steht in vorformulierten Vertragsbedingungen" a.standardTerms [standardCapSource],
  .fact "Der Entschädigungsbetrag weicht von § 451e ab" a.limitsCarrierAmount [standardCapSource],
  .fact "Der Verwender weist in geeigneter Weise auf den abweichenden Betrag hin" a.noticeOfDeviation [standardCapSource]]

def Removal.standardCapInvalid (a : Removal) : Guard := .all [
  a.applies standardCapSource,
  .fact "Die Begrenzung steht in vorformulierten Vertragsbedingungen" a.standardTerms [standardCapSource],
  .fact "Der Entschädigungsbetrag weicht von § 451e ab" a.limitsCarrierAmount [standardCapSource],
  .deny a.standardCap]

def Removal.senderLimit (a : Removal) : Guard := .all [
  a.applies senderLimitSource,
  .deny (.fact "Der Absender ist Verbraucher" a.consumer [senderLimitSource]),
  .fact "Die Entschädigung des Absenders nach § 414 wird durch vorformulierte Vertragsbedingungen begrenzt" a.limitsSender [senderLimitSource],
  .fact "Die Begrenzung steht in vorformulierten Vertragsbedingungen" a.standardTerms [senderLimitSource]]

def Removal.foreignLawStillApplies (a : Removal) : Guard := .all [
  a.applies foreignLawSource,
  .fact "Der Umzugsvertrag unterliegt ausländischem Recht" a.foreignLaw [foreignLawSource],
  .fact "Der Ort der Übernahme liegt im Inland" a.pickupDomestic [foreignLawSource],
  .fact "Der Ort der Ablieferung liegt im Inland" a.deliveryDomestic [foreignLawSource]]

/-- Eine vereinbarte Abweichung vom Höchstbetrag wirkt, wenn § 451h sie zulässt. -/
def Removal.agreedCapValid (a : Removal) : Bool :=
  a.standardCap.established ||
    (a.applies negotiationSource).established && a.limitsCarrierAmount == .yes &&
    (a.negotiated == .yes && a.consumer == .no || a.consumer == .yes && a.toDetriment == .no)

def Removal.effectiveCapCents (a : Removal) : Nat := if a.agreedCapValid then a.agreedCapCents else a.capCents

/-! ### § 451f -/

def Removal.deadlineDays (a : Removal) : Nat := if a.visible == .yes then 1 else 14

/-- Die Anzeige ist ausgeblieben oder nach Fristablauf eingegangen. -/
def Removal.lateNotice (a : Removal) : Bool :=
  match a.noticeDay with
  | some d => decide (d > a.deadlineDays)
  | none => decide (a.daysSinceDelivery > a.deadlineDays)

def Removal.visibleExpiry (a : Removal) : Guard := .all [
  a.applies visibleSource,
  .fact "Der Verlust oder die Beschädigung war äußerlich erkennbar" a.visible [visibleSource],
  .check "Die Anzeige unterblieb oder kam nach dem Tag nach der Ablieferung" a.lateNotice]

def Removal.hiddenExpiry (a : Removal) : Guard := .all [
  a.applies hiddenSource,
  .deny (.fact "Der Verlust oder die Beschädigung war äußerlich erkennbar" a.visible [hiddenSource]),
  .check "Die Anzeige unterblieb oder kam nach vierzehn Tagen" a.lateNotice]

def Removal.expiry (a : Removal) : Guard := .all [
  a.applies expirySource,
  .any [a.visibleExpiry, a.hiddenExpiry],
  .check "Der Frachtführer darf sich nach § 451g Nummer 2 auf § 451f berufen" (!a.noRelianceNotice.established)]

def Removal.barredByInformation (a : Removal) : Guard := .all [
  a.noRelianceNotice, .any [a.visibleExpiry, a.hiddenExpiry]]

/-- Entschädigung in Cent: erloschen oder befreit null, sonst Schaden, begrenzt auf den Höchstbetrag. -/
def Removal.compensation (a : Removal) : Nat :=
  if !(a.applies capSource).established then a.damageCents
  else if a.expiry.established || a.exemption.established then 0
  else if a.capLifted.established then a.damageCents
  else min a.damageCents a.effectiveCapCents

def Removal.findings (a : Removal) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "removal-contract" [removalSource] "Der Vertrag über Umzugsgut ist ein Umzugsvertrag" (a.applies removalSource),
   b "general-rules" [generalRulesSource] "Die Vorschriften des Ersten Unterabschnitts gelten, soweit die besonderen Vorschriften nichts anderes bestimmen" a.generalRules,
   b "dismantle" [dismantleSource] "Der Frachtführer schuldet Ab- und Aufbau der Möbel sowie Ver- und Entladen" (a.applies dismantleSource),
   b "ancillary" [ancillarySource] "Der Frachtführer schuldet gegenüber dem Verbraucher auch sonstige Umzugsleistungen wie Verpackung und Kennzeichnung" a.ancillary,
   b "ancillary-not-owed" [ancillarySource] "Gegenüber einem Unternehmer schuldet der Frachtführer sonstige Umzugsleistungen nicht kraft Gesetzes" a.ancillaryNotOwed,
   b "no-waybill" [noWaybillSource] "Der Absender muss keinen Frachtbrief ausstellen" (a.applies noWaybillSource),
   b "danger-general" [dangerGeneralSource] "Der Verbraucher muss nur allgemein und formlos über die Gefahr unterrichten" (a.dangerConsumer dangerGeneralSource),
   b "danger-duty-met" [dangerGeneralSource] "Der Verbraucher hat seine Unterrichtungspflicht erfüllt" a.dangerDutyMet,
   b "danger-duty-missed" [dangerGeneralSource] "Der Verbraucher hat den Frachtführer nicht allgemein unterrichtet" a.dangerDutyMissed,
   b "danger-business" [dangerGeneralSource] "Ein unternehmerischer Absender bleibt an § 410 gebunden" a.dangerBusiness,
   b "danger-carrier-informs" [dangerCarrierSource] "Der Frachtführer muss den Verbraucher über dessen Unterrichtungspflicht informieren" (a.dangerConsumer dangerCarrierSource),
   b "customs-info" [customsSource] "Der Frachtführer muss den Verbraucher über Zoll- und Verwaltungsvorschriften unterrichten" a.customsInfo,
   b "no-check" [noCheckSource] "Der Frachtführer muss die Urkunden und Auskünfte nicht auf Richtigkeit und Vollständigkeit prüfen" (a.applies noCheckSource),
   b "exemption" [exemptionSource, measuresSource] "Der Frachtführer ist von der Haftung befreit" a.exemption,
   b "exemption-blocked" [infoLiabilitySource] "Der Frachtführer darf sich auf die Haftungsbefreiung nicht berufen" a.noRelianceLiability,
   b "nr1-precious" [preciousSource] "Gefahr: Edelmetalle, Geld, Wertpapiere und Ähnliches" a.nr1,
   b "nr2-packing" [packingSource] "Gefahr: ungenügende Verpackung oder Kennzeichnung durch den Absender" a.nr2,
   b "nr3-sender-handling" [senderHandlingSource] "Gefahr: Behandeln, Verladen oder Entladen durch den Absender" a.nr3,
   b "nr4-container" [containerSource] "Gefahr: Beförderung nicht vom Frachtführer verpackten Gutes in Behältern" a.nr4,
   b "nr5-oversize" [oversizeSource] "Gefahr: zu großes oder schweres Gut trotz Hinweises" a.nr5,
   b "nr6-living" [livingSource] "Gefahr: lebende Tiere oder Pflanzen" a.nr6,
   b "nr7-natural" [naturalSource] "Gefahr: natürliche oder mangelhafte Beschaffenheit" a.nr7,
   b "presumption" [presumptionSource] "Es wird vermutet, dass der Schaden aus der Gefahr entstanden ist" a.presumed,
   b "may-rely" [measuresSource] "Der Frachtführer darf sich auf die Haftungsbefreiung berufen" a.mayRely,
   b "unable-to-rely" [measuresSource] "Der Frachtführer darf sich mangels Maßnahmen oder Weisungsbeachtung nicht berufen" a.unableToRely,
   b "cap" [capSource] "Die Haftung ist auf 620 Euro je Kubikmeter Laderaum begrenzt" a.cap,
   b "cap-lifted" [capSource, infoLiabilitySource] "Die Haftungsbegrenzung entfällt" a.capLifted,
   b "expiry" [expirySource] "Die Ansprüche wegen Verlust oder Beschädigung sind erloschen" a.expiry,
   b "expiry-visible" [visibleSource] "Erkennbarer Schaden nicht bis zum Tag nach der Ablieferung angezeigt" a.visibleExpiry,
   b "expiry-hidden" [hiddenSource] "Nicht erkennbarer Schaden nicht innerhalb von vierzehn Tagen angezeigt" a.hiddenExpiry,
   b "no-reliance-liability" [infoLiabilitySource] "Keine Berufung auf Haftungsbefreiung und -begrenzung ohne Unterrichtung bei Vertragsschluss" a.noRelianceLiability,
   b "no-reliance-notice" [infoNoticeSource] "Keine Berufung auf § 451f ohne Unterrichtung über die Schadensanzeige" a.noRelianceNotice,
   b "not-highlighted" [highlightSource] "Die Unterrichtung ist nicht drucktechnisch hervorgehoben" a.notHighlighted,
   b "consumer-bar" [consumerBarSource] "Zum Nachteil des Verbrauchers kann nicht abgewichen werden" a.consumerBar,
   b "deviation-needs-negotiation" [negotiationSource] "Abweichung nur durch im Einzelnen ausgehandelte Vereinbarung" a.deviationNeedsNegotiation,
   b "deviation-effective" [negotiationSource] "Die Abweichung ist wirksam" a.deviationEffective,
   b "deviation-void" [negotiationSource] "Die Abweichung ist unwirksam" a.deviationVoid,
   b "standard-cap" [standardCapSource] "Der abweichende Höchstbetrag in vorformulierten Bedingungen ist wirksam" a.standardCap,
   b "standard-cap-invalid" [standardCapSource] "Der abweichende Höchstbetrag in vorformulierten Bedingungen ist unwirksam" a.standardCapInvalid,
   b "sender-limit" [senderLimitSource] "Die Entschädigung des Absenders kann der Höhe nach beschränkt werden" a.senderLimit,
   b "foreign-law" [foreignLawSource] "Die Absätze 1 und 2 gelten trotz ausländischen Rechts" a.foreignLawStillApplies]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

/-- Regelfall: Privatumzug, vollständig unterrichtet, 40 Kubikmeter Laderaum, Schaden 30 000 Euro. -/
def base : Removal :=
  { subject := "Umzug Familie Weber", atTime := evaluation, freightContract := .yes, removalGoods := .yes,
    conventionOverrides := .no, consumer := .yes, dangerous := .yes, notifiedInGeneral := .yes,
    precious := .no, insufficientPacking := .no, senderHandled := .no, inContainer := .no, packedByCarrier := .yes,
    oversize := .no, warned := .no, insisted := .no, living := .no, naturalDefect := .no,
    damageOccurred := .yes, causeProven := .no, couldResult := .no, rebutted := .no,
    measuresTaken := .yes, instructionsFollowed := .yes, cargoCentiM3 := 4000, damageCents := 3000000,
    qualifiedFault := .no, visible := .yes, daysSinceDelivery := 1, noticeDay := some 1,
    informedLiability := .yes, hintedOptions := .yes, highlighted := .yes, relyingCarrier := .yes,
    receiverInformed := .yes, deviates := .no, negotiated := .no, toDetriment := .no, standardTerms := .no,
    limitsCarrierAmount := .no, agreedCapCents := 0, noticeOfDeviation := .no, limitsSender := .no,
    foreignLaw := .no, pickupDomestic := .yes, deliveryDomestic := .yes, pinnedVersionApplies := .yes }

def notRemoval : Removal := { base with removalGoods := .no }
def convention : Removal := { base with conventionOverrides := .yes }
def business : Removal := { base with consumer := .no }
def dangerMissed : Removal := { base with notifiedInGeneral := .no }
def preciousCase : Removal := { base with precious := .yes, couldResult := .yes }
def preciousProven : Removal := { base with precious := .yes, causeProven := .yes }
def preciousRebutted : Removal := { preciousCase with rebutted := .yes }
def preciousUninformed : Removal := { preciousCase with informedLiability := .no }
def preciousNotHighlighted : Removal := { preciousCase with highlighted := .no }
def preciousBusiness : Removal := { preciousCase with consumer := .no, informedLiability := .no }
def preciousNoMeasures : Removal := { preciousCase with measuresTaken := .no }
def senderPacked : Removal := { base with insufficientPacking := .yes, couldResult := .yes }
def senderLoaded : Removal := { base with senderHandled := .yes, couldResult := .yes }
def senderContainer : Removal := { base with inContainer := .yes, packedByCarrier := .no, couldResult := .yes }
def carrierContainer : Removal := { base with inContainer := .yes, packedByCarrier := .yes, couldResult := .yes }
def oversizeWarned : Removal := { base with oversize := .yes, warned := .yes, insisted := .yes, couldResult := .yes }
def oversizeUnwarned : Removal := { base with oversize := .yes, warned := .no, insisted := .no, couldResult := .yes }
def plants : Removal := { base with living := .yes, couldResult := .yes }
def naturalDefectCase : Removal := { base with naturalDefect := .yes, couldResult := .yes }
def uninformed : Removal := { base with informedLiability := .no }
def notHighlightedCase : Removal := { base with highlighted := .no }
def businessCap : Removal := { base with consumer := .no }
def qualified : Removal := { base with qualifiedFault := .yes }
def smallLoad : Removal := { base with cargoCentiM3 := 1000, damageCents := 500000 }
def hiddenInTime : Removal := { base with visible := .no, daysSinceDelivery := 10, noticeDay := some 10 }
def hiddenLate : Removal := { base with visible := .no, daysSinceDelivery := 20, noticeDay := some 15 }
def visibleLate : Removal := { base with noticeDay := some 3, daysSinceDelivery := 3 }
def noNoticeYet : Removal := { base with noticeDay := none, daysSinceDelivery := 1 }
def lateButUninformed : Removal := { visibleLate with receiverInformed := .no }
def standardTermsCap : Removal :=
  { business with standardTerms := .yes, limitsCarrierAmount := .yes, noticeOfDeviation := .yes, agreedCapCents := 1000000 }
def standardTermsNoNotice : Removal := { standardTermsCap with noticeOfDeviation := .no }
def consumerStandardTerms : Removal := { standardTermsCap with consumer := .yes, toDetriment := .yes }
def negotiatedCap : Removal :=
  { business with deviates := .yes, negotiated := .yes, limitsCarrierAmount := .yes, agreedCapCents := 5000000 }
def unnegotiated : Removal := { business with deviates := .yes, negotiated := .no }
def consumerDeviation : Removal := { base with deviates := .yes, toDetriment := .yes }
def consumerFavourable : Removal := { base with deviates := .yes, toDetriment := .no }
def senderLimited : Removal := { business with standardTerms := .yes, limitsSender := .yes }
def foreignDomestic : Removal := { base with foreignLaw := .yes }
def foreignAbroad : Removal := { foreignDomestic with deliveryDomestic := .no }

theorem scope_duties_waybill_danger_and_customs_follow_the_consumer_status :
    (base.applies removalSource).established ∧ (notRemoval.applies removalSource).established = false ∧
    base.generalRules.established ∧ convention.generalRules.established = false ∧
    notRemoval.generalRules.established = false ∧ (base.applies dismantleSource).established ∧
    base.ancillary.established ∧ base.ancillaryNotOwed.established = false ∧
    business.ancillary.established = false ∧ business.ancillaryNotOwed.established ∧
    (base.applies noWaybillSource).established ∧ (base.dangerConsumer dangerGeneralSource).established ∧
    base.dangerDutyMet.established ∧ base.dangerDutyMissed.established = false ∧ dangerMissed.dangerDutyMet.established = false ∧
    dangerMissed.dangerDutyMissed.established ∧ business.dangerBusiness.established ∧ base.dangerBusiness.established = false ∧
    business.dangerDutyMet.established = false ∧ base.customsInfo.established ∧ business.customsInfo.established = false ∧
    (base.applies noCheckSource).established := by
  decide +kernel

theorem exemptions_follow_the_listed_dangers_the_presumption_and_the_carriers_measures :
    base.exemption.established = false ∧ preciousCase.nr1.established ∧ preciousCase.presumed.established ∧
    preciousCase.exemption.established ∧ preciousCase.compensation = 0 ∧ preciousProven.exemption.established ∧
    preciousRebutted.exemption.established = false ∧ preciousUninformed.exemption.established = false ∧
    preciousUninformed.noRelianceLiability.established ∧ preciousNotHighlighted.exemption.established = false ∧
    preciousNotHighlighted.notHighlighted.established ∧ preciousBusiness.exemption.established ∧
    preciousNoMeasures.exemption.established = false ∧ preciousNoMeasures.unableToRely.established ∧
    senderPacked.nr2.established ∧ senderPacked.exemption.established ∧ senderLoaded.nr3.established ∧
    senderContainer.nr4.established ∧ carrierContainer.nr4.established = false ∧ carrierContainer.exemption.established = false ∧
    oversizeWarned.nr5.established ∧ oversizeUnwarned.nr5.established = false ∧ plants.nr6.established ∧
    naturalDefectCase.nr7.established ∧ base.danger.established = false := by
  decide +kernel

theorem compensation_is_capped_at_620_euro_per_cubic_metre_unless_the_cap_is_lifted :
    base.capCents = 2480000 ∧ base.cap.established ∧ base.compensation = 2480000 ∧ smallLoad.capCents = 620000 ∧
    smallLoad.compensation = 500000 ∧ businessCap.cap.established ∧ businessCap.compensation = 2480000 ∧
    uninformed.capLifted.established ∧ uninformed.cap.established = false ∧ uninformed.compensation = 3000000 ∧
    notHighlightedCase.compensation = 3000000 ∧ qualified.capLifted.established ∧ qualified.compensation = 3000000 ∧
    base.capLifted.established = false ∧ ({ base with cargoCentiM3 := 0 } : Removal).cap.established = false := by
  decide +kernel

theorem claims_expire_without_timely_notice_unless_the_receiver_was_not_informed :
    base.deadlineDays = 1 ∧ hiddenInTime.deadlineDays = 14 ∧ base.expiry.established = false ∧
    hiddenInTime.expiry.established = false ∧ hiddenInTime.compensation = 2480000 ∧ hiddenLate.hiddenExpiry.established ∧
    hiddenLate.expiry.established ∧ hiddenLate.compensation = 0 ∧ visibleLate.visibleExpiry.established ∧
    visibleLate.hiddenExpiry.established = false ∧ visibleLate.expiry.established ∧ visibleLate.compensation = 0 ∧
    noNoticeYet.expiry.established = false ∧ lateButUninformed.noRelianceNotice.established ∧
    lateButUninformed.barredByInformation.established ∧ lateButUninformed.expiry.established = false ∧
    lateButUninformed.compensation = 2480000 ∧ business.noRelianceNotice.established = false := by
  decide +kernel

theorem deviations_need_negotiation_standard_terms_need_notice_and_consumers_are_protected :
    business.deviationNeedsNegotiation.established ∧ base.deviationNeedsNegotiation.established = false ∧
    negotiatedCap.deviationEffective.established ∧ unnegotiated.deviationVoid.established ∧
    unnegotiated.deviationEffective.established = false ∧ consumerDeviation.consumerBar.established ∧
    consumerDeviation.deviationVoid.established ∧ consumerFavourable.deviationEffective.established ∧
    consumerFavourable.consumerBar.established = false ∧ standardTermsCap.standardCap.established ∧
    standardTermsCap.compensation = 1000000 ∧ standardTermsNoNotice.standardCap.established = false ∧
    standardTermsNoNotice.standardCapInvalid.established ∧ standardTermsNoNotice.compensation = 2480000 ∧
    consumerStandardTerms.standardCap.established = false ∧ consumerStandardTerms.standardCapInvalid.established ∧
    negotiatedCap.compensation = 3000000 ∧ senderLimited.senderLimit.established ∧ base.senderLimit.established = false ∧
    foreignDomestic.foreignLawStillApplies.established ∧ foreignAbroad.foreignLawStillApplies.established = false ∧
    base.foreignLawStillApplies.established = false := by
  decide +kernel

private def rcCase (id description : String) (a : Removal) : PackageCase :=
  ⟨"hgb-removal-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Beträge sind Cent, der Laderaum ist in Hundertstel Kubikmetern eingegeben. Vertrag, Verbrauchereigenschaft, Verpackung, Ursächlichkeit, Unterrichtung und Aushandeln werden als Belege eingegeben; die Frist der Schadensanzeige wird in Tagen nach der Ablieferung gerechnet."]⟩

def cases : List PackageCase := [
  rcCase "regular" "Ein Verbraucher lässt Umzugsgut über 40 Kubikmeter befördern; er ist vollständig unterrichtet, der Schaden von 30 000 Euro wird auf 24 800 Euro begrenzt." base,
  rcCase "not-removal" "Der Frachtvertrag betrifft kein Umzugsgut." notRemoval,
  rcCase "convention" "Ein anzuwendendes internationales Übereinkommen bestimmt etwas anderes." convention,
  rcCase "business" "Der Absender ist Unternehmer; die Pflicht zu sonstigen Umzugsleistungen und die Unterrichtungspflichten entfallen." business,
  rcCase "danger-missed" "Der Verbraucher hat den Frachtführer nicht über gefährliches Gut unterrichtet." dangerMissed,
  rcCase "precious" "Der Umzug umfasst Wertpapiere und Schmuck; der Schaden konnte daraus entstehen." preciousCase,
  rcCase "precious-proven" "Der Schaden ist an Edelmetallen bewiesen." preciousProven,
  rcCase "precious-rebutted" "Die Vermutung ist widerlegt." preciousRebutted,
  rcCase "precious-uninformed" "Der Frachtführer hat den Verbraucher bei Vertragsschluss nicht über die Haftungsbestimmungen unterrichtet." preciousUninformed,
  rcCase "precious-not-highlighted" "Die Unterrichtung ist nicht drucktechnisch hervorgehoben." preciousNotHighlighted,
  rcCase "precious-business" "Ein Unternehmer als Absender kann sich nicht auf § 451g berufen." preciousBusiness,
  rcCase "precious-no-measures" "Der Frachtführer hat nicht alle Maßnahmen getroffen." preciousNoMeasures,
  rcCase "sender-packed" "Der Absender hat das Gut ungenügend verpackt." senderPacked,
  rcCase "sender-loaded" "Der Absender hat das Gut selbst verladen." senderLoaded,
  rcCase "sender-container" "Das Gut ist vom Absender in Behältern verpackt worden." senderContainer,
  rcCase "carrier-container" "Der Frachtführer hat das Gut in den Behältern selbst verpackt." carrierContainer,
  rcCase "oversize-warned" "Das Gut passt nicht zu den Raumverhältnissen; der Absender besteht trotz Warnung auf Durchführung." oversizeWarned,
  rcCase "oversize-unwarned" "Das Gut passt nicht zu den Raumverhältnissen; der Frachtführer hat nicht gewarnt." oversizeUnwarned,
  rcCase "plants" "Der Umzug umfasst Pflanzen und Tiere." plants,
  rcCase "natural-defect" "Das Gut hat eine besonders schadensanfällige Beschaffenheit." naturalDefectCase,
  rcCase "uninformed" "Ohne Unterrichtung bei Vertragsschluss entfällt die Haftungsbegrenzung." uninformed,
  rcCase "not-highlighted" "Die Unterrichtung über die Haftung ist nicht hervorgehoben." notHighlightedCase,
  rcCase "business-cap" "Ein Unternehmer als Absender trägt den Schaden über der gesetzlichen Grenze." businessCap,
  rcCase "qualified-fault" "Der Schaden beruht auf qualifiziertem Verschulden des Frachtführers." qualified,
  rcCase "small-load" "Zehn Kubikmeter Laderaum und ein Schaden von 5 000 Euro." smallLoad,
  rcCase "hidden-in-time" "Ein nicht erkennbarer Schaden wird am zehnten Tag angezeigt." hiddenInTime,
  rcCase "hidden-late" "Ein nicht erkennbarer Schaden wird nach fünfzehn Tagen angezeigt." hiddenLate,
  rcCase "visible-late" "Ein erkennbarer Schaden wird erst am dritten Tag angezeigt." visibleLate,
  rcCase "no-notice-yet" "Es ist noch keine Anzeige erfolgt, die Frist läuft noch." noNoticeYet,
  rcCase "late-uninformed" "Die Anzeige ist verspätet, der Empfänger war aber nicht über die Schadensanzeige unterrichtet." lateButUninformed,
  rcCase "standard-terms-cap" "Vorformulierte Bedingungen setzen gegenüber einem Unternehmer 10 000 Euro mit Hinweis fest." standardTermsCap,
  rcCase "standard-terms-no-notice" "Wie zuvor, aber ohne Hinweis." standardTermsNoNotice,
  rcCase "consumer-standard-terms" "Vorformulierte Bedingungen belasten einen Verbraucher." consumerStandardTerms,
  rcCase "negotiated-cap" "Ein Unternehmer vereinbart im Einzelnen einen höheren Betrag." negotiatedCap,
  rcCase "unnegotiated" "Eine Abweichung gegenüber einem Unternehmer ist nicht ausgehandelt." unnegotiated,
  rcCase "consumer-deviation" "Eine Abrede belastet den Verbraucher." consumerDeviation,
  rcCase "consumer-favourable" "Eine Abrede begünstigt den Verbraucher." consumerFavourable,
  rcCase "sender-limited" "Vorformulierte Bedingungen beschränken die Entschädigung des unternehmerischen Absenders nach § 414." senderLimited,
  rcCase "foreign-law-domestic" "Ausländisches Recht, Übernahme und Ablieferung im Inland." foreignDomestic,
  rcCase "foreign-law-abroad" "Ausländisches Recht, Ablieferung im Ausland." foreignAbroad
]

end Examples

def package : Package :=
  ⟨"removal-contract", "Beförderung von Umzugsgut nach §§ 451–451h HGB", Examples.cases⟩

end GermanLegalLean.HGB.RemovalContract
