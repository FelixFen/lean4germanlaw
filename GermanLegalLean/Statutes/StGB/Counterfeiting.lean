import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Counterfeiting

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 146
abbrev s146N1 := "stgb.146.1.1.1.making-or-falsifying-money-with-intent-to-circulate"
abbrev s146N2 := "stgb.146.1.1.2.procuring-or-offering-false-money"
abbrev s146N3 := "stgb.146.1.1.3.circulating-false-money-as-genuine"
abbrev s146A1 := "stgb.146.1.1.punishment-for-counterfeiting-money"
abbrev s146A2 := "stgb.146.2.1.commercial-or-gang-counterfeiting"
abbrev s146A3a := "stgb.146.3.1.less-serious-case-of-paragraph-1"
abbrev s146A3b := "stgb.146.3.1.less-serious-case-of-paragraph-2"
-- § 147
abbrev s147A1 := "stgb.147.1.1.circulating-false-money-as-genuine"
abbrev s147R1 := "stgb.147.1.1.punishment-for-circulating-false-money"
abbrev s147A2 := "stgb.147.2.1.attempt-punishable"
-- § 148
abbrev s148N1 := "stgb.148.1.1.1.making-or-falsifying-official-stamps"
abbrev s148N2 := "stgb.148.1.1.2.procuring-false-official-stamps"
abbrev s148N3 := "stgb.148.1.1.3.using-or-circulating-false-official-stamps"
abbrev s148A1 := "stgb.148.1.1.punishment-for-forging-official-stamps"
abbrev s148A2a := "stgb.148.2.1.using-cancelled-stamps-again"
abbrev s148A2b := "stgb.148.2.1.punishment-for-using-cancelled-stamps"
abbrev s148A3 := "stgb.148.3.1.attempt-punishable"
-- § 149
abbrev s149N1 := "stgb.149.1.1.1.devices-suitable-for-the-forgery"
abbrev s149N2 := "stgb.149.1.1.2.paper-resembling-security-paper"
abbrev s149N3 := "stgb.149.1.1.3.holograms-and-security-components"
abbrev s149A1 := "stgb.149.1.1.preparing-a-forgery-by-handling-the-means"
abbrev s149R1a := "stgb.149.1.1.punishment-for-preparing-counterfeiting-of-money"
abbrev s149R1b := "stgb.149.1.1.punishment-for-preparing-other-forgery"
abbrev s149A2 := "stgb.149.2.1.no-punishment-after-voluntary-withdrawal"
abbrev s149A2N1 := "stgb.149.2.1.1.giving-up-and-averting-danger-or-completion"
abbrev s149A2N2 := "stgb.149.2.1.2.destroying-or-surrendering-the-means"
abbrev s149A3 := "stgb.149.3.1.earnest-effort-where-the-danger-is-averted-otherwise"
-- § 150
abbrev s150A := "stgb.150.1.confiscation-of-false-money-stamps-and-means"
-- § 151
abbrev s151A := "stgb.151.1.securities-equal-to-money-if-specially-secured"
abbrev s151N1 := "stgb.151.1.1.bearer-and-order-bonds-of-a-total-issue"
abbrev s151N2 := "stgb.151.1.2.shares"
abbrev s151N3 := "stgb.151.1.3.fund-units"
abbrev s151N4 := "stgb.151.1.4.coupons-and-certificates"
abbrev s151N5 := "stgb.151.1.5.travellers-cheques"
-- § 152
abbrev s152A := "stgb.152.1.sections-146-to-151-apply-to-foreign-money"
-- § 152a
abbrev s152aD := "stgb.152a.1.1.deception-in-legal-relations"
abbrev s152aN1 := "stgb.152a.1.1.1.making-or-falsifying-payment-instruments"
abbrev s152aN2 := "stgb.152a.1.1.2.procuring-or-using-false-payment-instruments"
abbrev s152aR1 := "stgb.152a.1.1.punishment-for-forging-payment-instruments"
abbrev s152aA2 := "stgb.152a.2.1.attempt-punishable"
abbrev s152aA3 := "stgb.152a.3.1.commercial-or-gang-forgery-of-payment-instruments"
abbrev s152aA4 := "stgb.152a.4.1.payment-instruments-specially-secured"
abbrev s152aA5 := "stgb.152a.5.1.preparation-of-stamp-forgery-and-confiscation"
-- § 152b
abbrev s152bA1 := "stgb.152b.1.1.forging-payment-cards-with-guarantee-function"
abbrev s152bA2 := "stgb.152b.2.1.commercial-or-gang-forgery-of-guarantee-cards"
abbrev s152bA3a := "stgb.152b.3.1.less-serious-case-of-paragraph-1"
abbrev s152bA3b := "stgb.152b.3.1.less-serious-case-of-paragraph-2"
abbrev s152bA4 := "stgb.152b.4.1.payment-cards-with-guarantee-function"
abbrev s152bA4N1 := "stgb.152b.4.1.1.enables-guaranteed-payment"
abbrev s152bA4N2 := "stgb.152b.4.1.2.specially-secured-against-imitation"
abbrev s152bA5 := "stgb.152b.5.1.preparation-of-money-forgery-and-confiscation"

/-- Strafrahmen in Monaten Freiheitsstrafe (ohne Geldstrafe). -/
def term (minMonths maxMonths : Nat) : Range := { minMonths, maxMonths }

/-- § 146 Abs. 1, § 152b Abs. 3: nicht unter einem Jahr. -/
def oneYearUp : Range := term 12 180
/-- §§ 146 Abs. 2, 152b Abs. 2: nicht unter zwei Jahren. -/
def twoYearsUp : Range := term 24 180
/-- §§ 146 Abs. 3, 152b Abs. 3: drei Monate bis fünf Jahre. -/
def threeMonthsToFive : Range := term 3 60
/-- §§ 146 Abs. 3, 152b Abs. 1 und 3: ein Jahr bis zehn Jahre. -/
def oneToTen : Range := term 12 120
/-- § 152a Abs. 3: sechs Monate bis zehn Jahre. -/
def sixMonthsToTen : Range := term 6 120
/-- §§ 147 Abs. 1, 148 Abs. 1, 149 Abs. 1 Alt. 1, 152a Abs. 1: bis zu fünf Jahren oder Geldstrafe. -/
def fiveYearsOrFine : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 149 Abs. 1 Alt. 2: bis zu zwei Jahren oder Geldstrafe. -/
def twoYearsOrFine : Range := { maxMonths := 24, fineMaxRates := some 360 }
/-- § 148 Abs. 2: bis zu einem Jahr oder Geldstrafe. -/
def oneYearOrFine : Range := { maxMonths := 12, fineMaxRates := some 360 }

structure Act where
  actor : String
  /-- Vorsatz hinsichtlich der Tat. -/
  intent : Evidence := .unknown
  /-- Minder schwerer Fall nach der Gesamtwürdigung. -/
  lesser : Evidence := .unknown
  -- Gegenstand (§§ 151, 152)
  domestic : Evidence := .unknown
  foreign : Evidence := .unknown
  money : Evidence := .unknown
  secured : Evidence := .unknown
  bond : Evidence := .unknown
  share : Evidence := .unknown
  fundUnit : Evidence := .unknown
  coupon : Evidence := .unknown
  travellerCheque : Evidence := .unknown
  stamp : Evidence := .unknown
  fake : Evidence := .unknown
  -- §§ 146 bis 148
  absCirc : Evidence := .unknown
  absUse : Evidence := .unknown
  counterfeits : Evidence := .unknown
  falsifiesHigher : Evidence := .unknown
  obtains : Evidence := .unknown
  offers : Evidence := .unknown
  circulates : Evidence := .unknown
  earlier : Evidence := .unknown
  usedReal : Evidence := .unknown
  commercial : Evidence := .unknown
  band : Evidence := .unknown
  aims : Evidence := .unknown
  begun : Evidence := .unknown
  completed : Evidence := .unknown
  usedStamp : Evidence := .unknown
  cancelRemoved : Evidence := .unknown
  usedValid : Evidence := .unknown
  -- §§ 149, 150
  prepMoney : Evidence := .unknown
  prepStamp : Evidence := .unknown
  device : Evidence := .unknown
  paper : Evidence := .unknown
  hologram : Evidence := .unknown
  handles : Evidence := .unknown
  voluntary : Evidence := .unknown
  givesUp : Evidence := .unknown
  dangerAverted : Evidence := .unknown
  completionPrevented : Evidence := .unknown
  meansDisposed : Evidence := .unknown
  thirdAverted : Evidence := .unknown
  earnest : Evidence := .unknown
  sectionOffence : Evidence := .unknown
  fakeMeans : Evidence := .unknown
  -- §§ 152a, 152b
  deception : Evidence := .unknown
  instrument : Evidence := .unknown
  designSecured : Evidence := .unknown
  falsifies : Evidence := .unknown
  passes : Evidence := .unknown
  uses : Evidence := .unknown
  guaranteeCard : Evidence := .unknown
  guaranteePay : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
def Act.minor (h : Act) (s : String) : Guard := f "Minder schwerer Fall" h.lesser s

-- §§ 151, 152: Gegenstand
def Act.n1_151 (h : Act) (s : String) : Guard := .all [
  f "Das Wertpapier ist durch Druck und Papierart gegen Nachahmung besonders gesichert" h.secured s,
  f "Inhaber- oder Orderschuldverschreibung, die Teil einer Gesamtemission ist und eine bestimmte Geldsumme verspricht" h.bond s]
def Act.n2_151 (h : Act) (s : String) : Guard := .all [
  f "Das Wertpapier ist durch Druck und Papierart gegen Nachahmung besonders gesichert" h.secured s,
  f "Aktie" h.share s]
def Act.n3_151 (h : Act) (s : String) : Guard := .all [
  f "Das Wertpapier ist durch Druck und Papierart gegen Nachahmung besonders gesichert" h.secured s,
  f "Von einer Kapitalverwaltungsgesellschaft ausgegebener Anteilschein" h.fundUnit s]
def Act.n4_151 (h : Act) (s : String) : Guard := .all [
  f "Das Wertpapier ist durch Druck und Papierart gegen Nachahmung besonders gesichert" h.secured s,
  f "Zins-, Gewinnanteil- oder Erneuerungsschein oder Zertifikat über Lieferung solcher Wertpapiere" h.coupon s]
def Act.n5_151 (h : Act) (s : String) : Guard := .all [
  f "Das Wertpapier ist durch Druck und Papierart gegen Nachahmung besonders gesichert" h.secured s,
  f "Reisescheck" h.travellerCheque s]
def Act.security151 (h : Act) (s : String) : Guard :=
  .any [h.n1_151 s, h.n2_151 s, h.n3_151 s, h.n4_151 s, h.n5_151 s]
def Act.origin (h : Act) (s : String) : Guard := .any [
  f "Der Gegenstand ist inländisch" h.domestic s,
  f "Der Gegenstand stammt aus einem fremden Währungsgebiet (§ 152)" h.foreign s]
/-- Geld im Sinne der §§ 146, 147, 149, 150: Geld oder gleichgestelltes Wertpapier, inländisch oder fremd. -/
def Act.cash (h : Act) (s : String) : Guard := .all [h.origin s, .any [f "Geld" h.money s, h.security151 s]]
def Act.stampObj (h : Act) (s : String) : Guard := .all [h.origin s, f "Amtliches Wertzeichen" h.stamp s]
def Act.applies152 (h : Act) (s : String) : Guard := .all [
  f "Der Gegenstand stammt aus einem fremden Währungsgebiet" h.foreign s,
  .any [f "Geld" h.money s, h.security151 s, f "Amtliches Wertzeichen" h.stamp s]]

-- § 146
def Act.n1_146 (h : Act) (s : String) : Guard := .all [h.vors s, h.cash s,
  f "In der Absicht, daß es als echt in Verkehr gebracht oder ein solches Inverkehrbringen ermöglicht werde" h.absCirc s,
  .any [f "Macht das Geld nach" h.counterfeits s,
        f "Verfälscht das Geld so, daß der Anschein eines höheren Wertes hervorgerufen wird" h.falsifiesHigher s]]
def Act.n2_146 (h : Act) (s : String) : Guard := .all [h.vors s, h.cash s,
  f "Das Geld ist falsch" h.fake s,
  f "In der Absicht, daß es als echt in Verkehr gebracht oder ein solches Inverkehrbringen ermöglicht werde" h.absCirc s,
  .any [f "Verschafft sich das falsche Geld" h.obtains s, f "Hält das falsche Geld feil" h.offers s]]
def Act.n3_146 (h : Act) (s : String) : Guard := .all [h.vors s, h.cash s,
  f "Das Geld ist falsch" h.fake s,
  f "Der Täter hat es unter den Voraussetzungen der Nummern 1 oder 2 nachgemacht, verfälscht oder sich verschafft" h.earlier s,
  f "Bringt das falsche Geld als echt in Verkehr" h.circulates s]
def Act.abs1_146 (h : Act) (s : String) : Guard := .any [h.n1_146 s, h.n2_146 s, h.n3_146 s]
def Act.group (h : Act) (s : String) : Guard := .any [
  f "Der Täter handelt gewerbsmäßig" h.commercial s,
  f "Der Täter handelt als Mitglied einer Bande, die sich zur fortgesetzten Begehung der Tat verbunden hat" h.band s]
def Act.abs2_146 (h : Act) (s : String) : Guard := .all [h.abs1_146 s, h.group s]
def Act.mild1_146 (h : Act) (s : String) : Guard := .all [h.abs1_146 s, h.minor s]
def Act.mild2_146 (h : Act) (s : String) : Guard := .all [h.abs2_146 s, h.minor s]

-- § 147
def Act.abs1_147 (h : Act) (s : String) : Guard := .all [h.vors s, h.cash s,
  f "Das Geld ist falsch" h.fake s,
  f "Bringt das falsche Geld als echt in Verkehr" h.circulates s,
  .neg (h.abs1_146 s)]
def Act.attempt (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Der Täter will die Tat begehen" h.aims s,
  f "Setzt nach seiner Vorstellung unmittelbar dazu an" h.begun s,
  .neg (f "Die Tat ist vollendet" h.completed s)]
def Act.attempt147 (h : Act) (s : String) : Guard := .all [h.attempt s, .neg (h.abs1_146 s)]

-- § 148
def Act.n1_148 (h : Act) (s : String) : Guard := .all [h.vors s, h.stampObj s,
  f "In der Absicht, daß sie als echt verwendet oder in Verkehr gebracht oder ein solches Verwenden oder Inverkehrbringen ermöglicht werde" h.absUse s,
  .any [f "Macht die Wertzeichen nach" h.counterfeits s,
        f "Verfälscht die Wertzeichen so, daß der Anschein eines höheren Wertes hervorgerufen wird" h.falsifiesHigher s]]
def Act.n2_148 (h : Act) (s : String) : Guard := .all [h.vors s, h.stampObj s,
  f "Das Wertzeichen ist falsch" h.fake s,
  f "In der Absicht, daß sie als echt verwendet oder in Verkehr gebracht werden" h.absUse s,
  f "Verschafft sich das falsche Wertzeichen" h.obtains s]
def Act.n3_148 (h : Act) (s : String) : Guard := .all [h.vors s, h.stampObj s,
  f "Das Wertzeichen ist falsch" h.fake s,
  .any [f "Verwendet das falsche Wertzeichen als echt" h.usedReal s, f "Hält es feil" h.offers s,
        f "Bringt es in Verkehr" h.circulates s]]
def Act.abs1_148 (h : Act) (s : String) : Guard := .any [h.n1_148 s, h.n2_148 s, h.n3_148 s]
def Act.abs2_148 (h : Act) (s : String) : Guard := .all [h.vors s, h.stampObj s,
  f "Das Wertzeichen ist bereits verwendet worden" h.usedStamp s,
  f "Das Entwertungszeichen ist beseitigt worden" h.cancelRemoved s,
  .any [f "Verwendet es als gültig" h.usedValid s, f "Bringt es in Verkehr" h.circulates s]]

-- § 149
def Act.n1_149 (h : Act) (s : String) : Guard :=
  f "Platten, Formen, Drucksätze, Druckstöcke, Negative, Matrizen, Computerprogramme oder ähnliche Vorrichtungen, die ihrer Art nach zur Begehung der Tat geeignet sind" h.device s
def Act.n2_149 (h : Act) (s : String) : Guard :=
  f "Papier, das einer gegen Nachahmung besonders gesicherten Papierart gleicht oder zum Verwechseln ähnlich ist" h.paper s
def Act.n3_149 (h : Act) (s : String) : Guard :=
  f "Hologramme oder andere Bestandteile, die der Sicherung gegen Fälschung dienen" h.hologram s
def Act.core149 (h : Act) (s : String) : Guard := .all [h.vors s,
  .any [h.n1_149 s, h.n2_149 s, h.n3_149 s],
  f "Stellt her, verschafft sich oder einem anderen, hält feil, verwahrt oder überläßt einem anderen" h.handles s]
def Act.prep149 (h : Act) (s : String) : Guard := .all [h.core149 s,
  .any [f "Bereitet eine Fälschung von Geld vor" h.prepMoney s,
        f "Bereitet eine Fälschung von Wertzeichen vor" h.prepStamp s]]
def Act.n1_149_2 (h : Act) (s : String) : Guard := .all [
  f "Der Täter handelt freiwillig" h.voluntary s,
  f "Gibt die Ausführung der vorbereiteten Tat auf" h.givesUp s,
  .any [f "Wendet eine von ihm verursachte Gefahr weiterer Vorbereitung oder Ausführung ab" h.dangerAverted s,
        f "Verhindert die Vollendung der Tat" h.completionPrevented s]]
def Act.n2_149_2 (h : Act) (s : String) : Guard :=
  f "Vernichtet die Fälschungsmittel, soweit noch vorhanden und brauchbar, macht sie unbrauchbar, zeigt sie einer Behörde an oder liefert sie dort ab" h.meansDisposed s
def Act.exempt2_149 (h : Act) (s : String) : Guard := .all [h.prep149 s, h.n1_149_2 s, h.n2_149_2 s]
def Act.abs3_149 (h : Act) (s : String) : Guard := .all [h.prep149 s,
  f "Ohne Zutun des Täters wird die Gefahr abgewendet oder die Vollendung der Tat verhindert" h.thirdAverted s,
  f "Der Täter bemüht sich freiwillig und ernsthaft, dieses Ziel zu erreichen" h.earnest s,
  h.n2_149_2 s]
def Act.exempt149 (h : Act) (s : String) : Guard := .any [h.exempt2_149 s, h.abs3_149 s]
def Act.punish149 (h : Act) (s : String) : Guard := .all [h.prep149 s, .neg (h.exempt149 s)]
def Act.high149 (h : Act) (s : String) : Guard := .all [h.punish149 s, f "Er bereitet eine Geldfälschung vor" h.prepMoney s]
def Act.low149 (h : Act) (s : String) : Guard :=
  .all [h.punish149 s, .neg (f "Er bereitet eine Geldfälschung vor" h.prepMoney s)]

-- § 150
def Act.confiscation150 (h : Act) (s : String) : Guard := .all [
  f "Eine Straftat nach diesem Abschnitt ist begangen worden" h.sectionOffence s,
  .any [.all [h.cash s, f "Das Geld ist falsch" h.fake s],
        .all [h.stampObj s, .any [f "Das Wertzeichen ist falsch" h.fake s,
                                  f "Das Wertzeichen ist entwertet" h.usedStamp s]],
        f "Fälschungsmittel im Sinne des § 149" h.fakeMeans s]]

-- § 152a
def Act.purpose152a (h : Act) (s : String) : Guard :=
  f "Zur Täuschung im Rechtsverkehr oder um eine solche Täuschung zu ermöglichen" h.deception s
def Act.abs4_152a (h : Act) (s : String) : Guard := .all [
  f "Zahlungskarte, Scheck, Wechsel oder anderes körperliches unbares Zahlungsinstrument" h.instrument s,
  f "Durch Ausgestaltung oder Codierung besonders gegen Nachahmung gesichert" h.designSecured s]
def Act.make152a (h : Act) (s : String) : Guard := .any [
  f "Macht das Zahlungsinstrument nach" h.counterfeits s, f "Verfälscht das Zahlungsinstrument" h.falsifies s]
def Act.deal152a (h : Act) (s : String) : Guard := .all [f "Das Zahlungsinstrument ist falsch" h.fake s,
  .any [f "Verschafft es sich oder einem anderen" h.obtains s, f "Hält es feil" h.offers s,
        f "Überläßt es einem anderen" h.passes s, f "Gebraucht es" h.uses s]]
def Act.n1_152a (h : Act) (s : String) : Guard := .all [h.vors s, h.purpose152a s, h.abs4_152a s, h.make152a s]
def Act.n2_152a (h : Act) (s : String) : Guard := .all [h.vors s, h.purpose152a s, h.abs4_152a s, h.deal152a s]
def Act.abs1_152a (h : Act) (s : String) : Guard := .any [h.n1_152a s, h.n2_152a s]
def Act.attempt152a (h : Act) (s : String) : Guard := .all [h.attempt s, .neg (h.abs1_152a s)]
def Act.abs3_152a (h : Act) (s : String) : Guard := .all [h.abs1_152a s, h.group s]
def Act.abs5_152a (h : Act) (s : String) : Guard := .all [h.core149 s,
  f "Die Vorbereitung bezieht sich auf die Fälschung von Wertzeichen" h.prepStamp s]

-- § 152b
def Act.n1_152b_4 (h : Act) (s : String) : Guard :=
  f "Ermöglicht, den Aussteller im Zahlungsverkehr zu einer garantierten Zahlung zu veranlassen" h.guaranteePay s
def Act.n2_152b_4 (h : Act) (s : String) : Guard :=
  f "Durch Ausgestaltung oder Codierung besonders gegen Nachahmung gesichert" h.designSecured s
def Act.abs4_152b (h : Act) (s : String) : Guard := .all [
  f "Kreditkarte oder sonstige Karte" h.guaranteeCard s, h.n1_152b_4 s, h.n2_152b_4 s]
def Act.abs1_152b (h : Act) (s : String) : Guard := .all [h.vors s, h.purpose152a s, h.abs4_152b s,
  .any [h.make152a s, h.deal152a s]]
def Act.abs2_152b (h : Act) (s : String) : Guard := .all [h.abs1_152b s, h.group s]
def Act.mild1_152b (h : Act) (s : String) : Guard := .all [h.abs1_152b s, h.minor s]
def Act.mild2_152b (h : Act) (s : String) : Guard := .all [h.abs2_152b s, h.minor s]
def Act.abs5_152b (h : Act) (s : String) : Guard := .all [h.core149 s,
  f "Die Vorbereitung bezieht sich auf die Fälschung von Geld" h.prepMoney s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-146-n1" s146N1 "Nachmachen oder Verfälschen von Geld in Verbreitungsabsicht" (h.n1_146 s146N1),
   b "stgb-146-n2" s146N2 "Sichverschaffen oder Feilhalten von falschem Geld in Verbreitungsabsicht" (h.n2_146 s146N2),
   b "stgb-146-n3" s146N3 "Inverkehrbringen selbst hergestellten oder verschafften falschen Geldes" (h.n3_146 s146N3),
   b "stgb-146-1" s146A1 (t "Geldfälschung" oneYearUp) (h.abs1_146 s146A1),
   b "stgb-146-2" s146A2 (t "Gewerbs- oder bandenmäßige Geldfälschung" twoYearsUp) (h.abs2_146 s146A2),
   b "stgb-146-3a" s146A3a (t "Minder schwerer Fall der Geldfälschung nach Absatz 1" threeMonthsToFive) (h.mild1_146 s146A3a),
   b "stgb-146-3b" s146A3b (t "Minder schwerer Fall der Geldfälschung nach Absatz 2" oneToTen) (h.mild2_146 s146A3b),
   b "stgb-147-1" s147A1 "Inverkehrbringen von Falschgeld abgesehen von § 146" (h.abs1_147 s147A1),
   b "stgb-147-r1" s147R1 (t "Inverkehrbringen von Falschgeld" fiveYearsOrFine) (h.abs1_147 s147R1),
   b "stgb-147-2" s147A2 "Der Versuch ist strafbar" (h.attempt147 s147A2),
   b "stgb-148-n1" s148N1 "Nachmachen oder Verfälschen amtlicher Wertzeichen in Verwendungsabsicht" (h.n1_148 s148N1),
   b "stgb-148-n2" s148N2 "Sichverschaffen falscher amtlicher Wertzeichen in Verwendungsabsicht" (h.n2_148 s148N2),
   b "stgb-148-n3" s148N3 "Verwenden, Feilhalten oder Inverkehrbringen falscher amtlicher Wertzeichen" (h.n3_148 s148N3),
   b "stgb-148-1" s148A1 (t "Wertzeichenfälschung" fiveYearsOrFine) (h.abs1_148 s148A1),
   b "stgb-148-2a" s148A2a "Erneutes Verwenden entwerteter Wertzeichen" (h.abs2_148 s148A2a),
   b "stgb-148-2b" s148A2b (t "Verwenden entwerteter Wertzeichen" oneYearOrFine) (h.abs2_148 s148A2b),
   b "stgb-148-3" s148A3 "Der Versuch ist strafbar" (.all [h.attempt s148A3, .neg (h.abs1_148 s148A3)]),
   b "stgb-149-n1" s149N1 "Vorrichtungen, die zur Fälschung geeignet sind" (.all [h.core149 s149N1, h.n1_149 s149N1]),
   b "stgb-149-n2" s149N2 "Papier, das gesichertem Papier gleicht" (.all [h.core149 s149N2, h.n2_149 s149N2]),
   b "stgb-149-n3" s149N3 "Hologramme und Sicherungsbestandteile" (.all [h.core149 s149N3, h.n3_149 s149N3]),
   b "stgb-149-1" s149A1 "Vorbereitung der Fälschung von Geld oder Wertzeichen" (h.prep149 s149A1),
   b "stgb-149-r1a" s149R1a (t "Vorbereitung einer Geldfälschung" fiveYearsOrFine) (h.high149 s149R1a),
   b "stgb-149-r1b" s149R1b (t "Vorbereitung einer anderen Fälschung" twoYearsOrFine) (h.low149 s149R1b),
   b "stgb-149-2" s149A2 "Nicht strafbar: freiwilliger Rücktritt vom Vorbereiten" (h.exempt2_149 s149A2),
   b "stgb-149-2n1" s149A2N1 "Aufgeben der Tat und Abwenden der Gefahr oder der Vollendung" (h.n1_149_2 s149A2N1),
   b "stgb-149-2n2" s149A2N2 "Vernichten oder Abliefern der Fälschungsmittel" (h.n2_149_2 s149A2N2),
   b "stgb-149-3" s149A3 "Nicht strafbar: ernsthaftes Bemühen, wenn die Gefahr ohne Zutun abgewendet wird" (h.abs3_149 s149A3),
   b "stgb-150" s150A "Einziehung des Falschgelds, der falschen Wertzeichen und der Fälschungsmittel" (h.confiscation150 s150A),
   b "stgb-151" s151A "Wertpapiere stehen dem Geld gleich, wenn sie besonders gesichert sind" (h.security151 s151A),
   b "stgb-151-n1" s151N1 "Gleichgestellt: Inhaber- und Orderschuldverschreibungen" (h.n1_151 s151N1),
   b "stgb-151-n2" s151N2 "Gleichgestellt: Aktien" (h.n2_151 s151N2),
   b "stgb-151-n3" s151N3 "Gleichgestellt: Anteilscheine" (h.n3_151 s151N3),
   b "stgb-151-n4" s151N4 "Gleichgestellt: Zins-, Gewinnanteil- und Erneuerungsscheine" (h.n4_151 s151N4),
   b "stgb-151-n5" s151N5 "Gleichgestellt: Reiseschecks" (h.n5_151 s151N5),
   b "stgb-152" s152A "§§ 146 bis 151 gelten auch für Geld, Wertzeichen und Wertpapiere eines fremden Währungsgebiets" (h.applies152 s152A),
   b "stgb-152a-d" s152aD "Täuschung im Rechtsverkehr" (h.purpose152a s152aD),
   b "stgb-152a-n1" s152aN1 "Nachmachen oder Verfälschen von Zahlungsinstrumenten" (h.n1_152a s152aN1),
   b "stgb-152a-n2" s152aN2 "Verschaffen, Feilhalten, Überlassen oder Gebrauchen falscher Zahlungsinstrumente" (h.n2_152a s152aN2),
   b "stgb-152a-r1" s152aR1 (t "Fälschung von Zahlungskarten, Schecks und Wechseln" fiveYearsOrFine) (h.abs1_152a s152aR1),
   b "stgb-152a-2" s152aA2 "Der Versuch ist strafbar" (h.attempt152a s152aA2),
   b "stgb-152a-3" s152aA3 (t "Gewerbs- oder bandenmäßige Fälschung von Zahlungsinstrumenten" sixMonthsToTen) (h.abs3_152a s152aA3),
   b "stgb-152a-4" s152aA4 "Gesichertes körperliches unbares Zahlungsinstrument" (h.abs4_152a s152aA4),
   b "stgb-152a-5" s152aA5 "Vorbereitung der Fälschung von Wertzeichen" (h.abs5_152a s152aA5),
   b "stgb-152a-5c" s152aA5 "Einziehung nach § 150" (h.confiscation150 s152aA5),
   b "stgb-152b-1" s152bA1 (t "Fälschung von Zahlungskarten mit Garantiefunktion" oneToTen) (h.abs1_152b s152bA1),
   b "stgb-152b-2" s152bA2 (t "Gewerbs- oder bandenmäßige Fälschung von Garantiekarten" twoYearsUp) (h.abs2_152b s152bA2),
   b "stgb-152b-3a" s152bA3a (t "Minder schwerer Fall nach Absatz 1" threeMonthsToFive) (h.mild1_152b s152bA3a),
   b "stgb-152b-3b" s152bA3b (t "Minder schwerer Fall nach Absatz 2" oneToTen) (h.mild2_152b s152bA3b),
   b "stgb-152b-4" s152bA4 "Zahlungskarte mit Garantiefunktion" (h.abs4_152b s152bA4),
   b "stgb-152b-4n1" s152bA4N1 "Ermöglicht eine garantierte Zahlung" (h.n1_152b_4 s152bA4N1),
   b "stgb-152b-4n2" s152bA4N2 "Besonders gegen Nachahmung gesichert" (h.n2_152b_4 s152bA4N2),
   b "stgb-152b-5" s152bA5 "Vorbereitung der Fälschung von Geld" (h.abs5_152b s152bA5),
   b "stgb-152b-5c" s152bA5 "Einziehung nach § 150" (h.confiscation150 s152bA5)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
/-- Nachmachen von Euro-Geld in Verbreitungsabsicht. -/
def maker : Act := { base with 
  intent := .yes, lesser := .no, domestic := .yes, foreign := .no, money := .yes,
  secured := .no, bond := .no, share := .no, fundUnit := .no, coupon := .no, travellerCheque := .no, stamp := .no,
  fake := .yes, absCirc := .yes, counterfeits := .yes, falsifiesHigher := .no, obtains := .no, offers := .no,
  circulates := .no, earlier := .no, commercial := .no, band := .no, aims := .no, begun := .no, completed := .no }
/-- Gutgläubig erhaltenes Falschgeld wird in Kenntnis weitergegeben. -/
def passer : Act := { maker with counterfeits := .no, absCirc := .no, circulates := .yes }
/-- Nachgemachte Briefmarke. -/
def stampMaker : Act := { maker with 
  money := .no, stamp := .yes, absCirc := .no, absUse := .yes,
  usedReal := .no, usedStamp := .no, cancelRemoved := .no, usedValid := .no }
/-- Besitz einer Druckplatte zur Geldfälschung. -/
def plates : Act := { base with 
  intent := .yes, lesser := .no, device := .yes, paper := .no, hologram := .no,
  handles := .yes, prepMoney := .yes, prepStamp := .no, voluntary := .no, givesUp := .no, dangerAverted := .no,
  completionPrevented := .no, meansDisposed := .no, thirdAverted := .no, earnest := .no,
  sectionOffence := .yes, fakeMeans := .yes, domestic := .yes, foreign := .no, money := .yes, fake := .yes,
  secured := .no, stamp := .no, usedStamp := .no }
/-- Nachgemachte Girokarte. -/
def card : Act := { base with 
  intent := .yes, lesser := .no, deception := .yes, instrument := .yes, designSecured := .yes,
  counterfeits := .yes, falsifies := .no, fake := .no, obtains := .no, offers := .no, passes := .no, uses := .no,
  commercial := .no, band := .no, guaranteeCard := .no, guaranteePay := .no, aims := .no, begun := .no, completed := .no,
  device := .no, paper := .no, hologram := .yes, handles := .yes, prepMoney := .no, prepStamp := .no }

theorem money_forgery_needs_intent_the_aim_to_circulate_and_the_object :
    (maker.abs1_146 s146A1).established ∧
    (maker.n1_146 s146N1).established ∧
    (({ maker with intent := .no } : Act).abs1_146 s146A1).established == false ∧
    (({ maker with absCirc := .no } : Act).abs1_146 s146A1).established == false ∧
    (({ maker with absCirc := .unknown } : Act).abs1_146 s146A1).established == false ∧
    (({ maker with money := .no } : Act).abs1_146 s146A1).established == false ∧
    (({ maker with domestic := .no } : Act).abs1_146 s146A1).established == false ∧
    (({ maker with counterfeits := .no } : Act).abs1_146 s146A1).established == false ∧
    (({ maker with counterfeits := .no, falsifiesHigher := .yes } : Act).n1_146 s146N1).established ∧
    (({ maker with counterfeits := .no, obtains := .yes } : Act).n2_146 s146N2).established ∧
    (({ maker with counterfeits := .no, offers := .yes, absCirc := .no } : Act).abs1_146 s146A1).established == false ∧
    (({ passer with earlier := .yes, absCirc := .yes } : Act).n3_146 s146N3).established ∧
    (({ passer with earlier := .no, absCirc := .yes } : Act).n3_146 s146N3).established == false ∧
    (({ maker with commercial := .yes } : Act).abs2_146 s146A2).established ∧
    (({ maker with band := .yes } : Act).abs2_146 s146A2).established ∧
    (maker.abs2_146 s146A2).established == false ∧
    (({ maker with commercial := .yes, lesser := .yes } : Act).mild2_146 s146A3b).established ∧
    (({ maker with lesser := .yes } : Act).mild1_146 s146A3a).established ∧
    (({ maker with lesser := .unknown } : Act).mild1_146 s146A3a).established == false ∧
    (maker.mild1_146 s146A3a).established == false ∧
    oneYearUp.valid ∧ twoYearsUp.valid ∧ threeMonthsToFive.valid ∧ oneToTen.valid := by
  decide +kernel

theorem circulating_false_money_is_subsidiary_to_the_forgery_and_the_attempt_is_punishable :
    (passer.abs1_147 s147A1).established ∧
    (passer.abs1_147 s147R1).established ∧
    (({ passer with absCirc := .yes, earlier := .yes } : Act).abs1_147 s147A1).established == false ∧
    (({ passer with counterfeits := .yes, absCirc := .unknown } : Act).abs1_147 s147A1).established == false ∧
    (({ passer with circulates := .no } : Act).abs1_147 s147A1).established == false ∧
    (({ passer with fake := .no } : Act).abs1_147 s147A1).established == false ∧
    (({ passer with intent := .no } : Act).abs1_147 s147A1).established == false ∧
    (({ passer with money := .no } : Act).abs1_147 s147A1).established == false ∧
    (({ passer with circulates := .no, aims := .yes, begun := .yes } : Act).attempt147 s147A2).established ∧
    (({ passer with circulates := .no, aims := .yes, begun := .yes, completed := .yes } : Act).attempt147 s147A2).established == false ∧
    (({ passer with circulates := .no, aims := .yes, begun := .no } : Act).attempt147 s147A2).established == false ∧
    (({ passer with circulates := .no, aims := .yes, begun := .yes, completed := .unknown } : Act).attempt147 s147A2).established == false ∧
    fiveYearsOrFine.valid := by
  decide +kernel

theorem official_stamps_need_the_aim_to_use_or_the_cancellation_removed :
    (stampMaker.abs1_148 s148A1).established ∧
    (stampMaker.n1_148 s148N1).established ∧
    (({ stampMaker with absUse := .no } : Act).abs1_148 s148A1).established == false ∧
    (({ stampMaker with stamp := .no } : Act).abs1_148 s148A1).established == false ∧
    (({ stampMaker with intent := .no } : Act).abs1_148 s148A1).established == false ∧
    (({ stampMaker with counterfeits := .no, obtains := .yes } : Act).n2_148 s148N2).established ∧
    (({ stampMaker with counterfeits := .no, absUse := .unknown, obtains := .yes } : Act).n2_148 s148N2).established == false ∧
    (({ stampMaker with counterfeits := .no, absUse := .no, usedReal := .yes } : Act).n3_148 s148N3).established ∧
    (({ stampMaker with counterfeits := .no, absUse := .no, usedReal := .yes, fake := .no } : Act).n3_148 s148N3).established == false ∧
    (({ stampMaker with usedStamp := .yes, cancelRemoved := .yes, usedValid := .yes } : Act).abs2_148 s148A2a).established ∧
    (({ stampMaker with usedStamp := .yes, cancelRemoved := .no, usedValid := .yes } : Act).abs2_148 s148A2a).established == false ∧
    (({ stampMaker with usedStamp := .yes, cancelRemoved := .yes, usedValid := .no, circulates := .yes } : Act).abs2_148 s148A2b).established ∧
    (({ stampMaker with usedStamp := .yes, cancelRemoved := .yes, usedValid := .no } : Act).abs2_148 s148A2b).established == false ∧
    (({ stampMaker with aims := .yes, begun := .yes } : Act).attempt s148A3).established ∧
    (({ stampMaker with aims := .yes, begun := .yes, completed := .yes } : Act).attempt s148A3).established == false ∧
    fiveYearsOrFine.valid ∧ oneYearOrFine.valid := by
  decide +kernel

theorem preparing_a_forgery_is_punishable_unless_the_offender_withdraws_voluntarily :
    (plates.prep149 s149A1).established ∧
    (plates.high149 s149R1a).established ∧
    (plates.low149 s149R1b).established == false ∧
    (({ plates with prepMoney := .no, prepStamp := .yes } : Act).low149 s149R1b).established ∧
    (({ plates with prepMoney := .no, prepStamp := .yes } : Act).high149 s149R1a).established == false ∧
    (({ plates with device := .no } : Act).prep149 s149A1).established == false ∧
    (({ plates with device := .no, hologram := .yes } : Act).n3_149 s149N3).established ∧
    (({ plates with device := .no, paper := .yes } : Act).n2_149 s149N2).established ∧
    (({ plates with handles := .no } : Act).prep149 s149A1).established == false ∧
    (({ plates with intent := .no } : Act).prep149 s149A1).established == false ∧
    (({ plates with prepMoney := .no } : Act).prep149 s149A1).established == false ∧
    (({ plates with voluntary := .yes, givesUp := .yes, dangerAverted := .yes, meansDisposed := .yes } : Act).exempt2_149 s149A2).established ∧
    (({ plates with voluntary := .yes, givesUp := .yes, dangerAverted := .yes, meansDisposed := .yes } : Act).high149 s149R1a).established == false ∧
    (({ plates with voluntary := .yes, givesUp := .yes, completionPrevented := .yes, meansDisposed := .yes } : Act).n1_149_2 s149A2N1).established ∧
    (({ plates with voluntary := .no, givesUp := .yes, dangerAverted := .yes, meansDisposed := .yes } : Act).exempt2_149 s149A2).established == false ∧
    (({ plates with voluntary := .yes, givesUp := .yes, dangerAverted := .yes, meansDisposed := .no } : Act).exempt2_149 s149A2).established == false ∧
    (({ plates with voluntary := .yes, givesUp := .yes, dangerAverted := .yes, meansDisposed := .unknown } : Act).high149 s149R1a).established == false ∧
    (({ plates with voluntary := .yes, givesUp := .yes, dangerAverted := .no, completionPrevented := .no, meansDisposed := .yes } : Act).exempt2_149 s149A2).established == false ∧
    (({ plates with thirdAverted := .yes, earnest := .yes, meansDisposed := .yes } : Act).abs3_149 s149A3).established ∧
    (({ plates with thirdAverted := .yes, earnest := .yes, meansDisposed := .yes } : Act).high149 s149R1a).established == false ∧
    (({ plates with thirdAverted := .yes, earnest := .no, meansDisposed := .yes } : Act).abs3_149 s149A3).established == false ∧
    (({ plates with thirdAverted := .no, earnest := .yes, meansDisposed := .yes } : Act).abs3_149 s149A3).established == false ∧
    (plates.confiscation150 s150A).established ∧
    (({ plates with sectionOffence := .no } : Act).confiscation150 s150A).established == false ∧
    (({ plates with fakeMeans := .no, fake := .no } : Act).confiscation150 s150A).established == false ∧
    (({ plates with fakeMeans := .no, fake := .yes } : Act).confiscation150 s150A).established ∧
    fiveYearsOrFine.valid ∧ twoYearsOrFine.valid := by
  decide +kernel

theorem securities_equal_money_only_if_secured_and_foreign_money_is_covered :
    (({ maker with money := .no, secured := .yes, share := .yes } : Act).abs1_146 s146A1).established ∧
    (({ maker with money := .no, secured := .yes, share := .yes } : Act).n2_151 s151N2).established ∧
    (({ maker with money := .no, secured := .no, share := .yes } : Act).abs1_146 s146A1).established == false ∧
    (({ maker with money := .no, secured := .unknown, share := .yes } : Act).security151 s151A).established == false ∧
    (({ maker with money := .no, secured := .yes, share := .no } : Act).security151 s151A).established == false ∧
    (({ maker with secured := .yes, bond := .yes } : Act).n1_151 s151N1).established ∧
    (({ maker with secured := .yes, fundUnit := .yes } : Act).n3_151 s151N3).established ∧
    (({ maker with secured := .yes, coupon := .yes } : Act).n4_151 s151N4).established ∧
    (({ maker with secured := .yes, travellerCheque := .yes } : Act).n5_151 s151N5).established ∧
    (({ maker with secured := .yes, travellerCheque := .no } : Act).n5_151 s151N5).established == false ∧
    (({ maker with domestic := .no, foreign := .yes } : Act).abs1_146 s146A1).established ∧
    (({ maker with domestic := .no, foreign := .yes } : Act).applies152 s152A).established ∧
    (({ maker with domestic := .no, foreign := .no } : Act).abs1_146 s146A1).established == false ∧
    (({ maker with domestic := .yes, foreign := .no } : Act).applies152 s152A).established == false ∧
    (({ maker with domestic := .no, foreign := .unknown } : Act).abs1_146 s146A1).established == false ∧
    (({ stampMaker with domestic := .no, foreign := .yes } : Act).abs1_148 s148A1).established ∧
    (({ stampMaker with domestic := .no, foreign := .yes } : Act).applies152 s152A).established ∧
    (({ stampMaker with domestic := .no, foreign := .yes, stamp := .no } : Act).applies152 s152A).established == false := by
  decide +kernel

theorem payment_cards_need_deception_and_security_and_guarantee_cards_are_punished_more_heavily :
    (card.abs1_152a s152aR1).established ∧
    (card.n1_152a s152aN1).established ∧
    (({ card with deception := .no } : Act).abs1_152a s152aR1).established == false ∧
    (({ card with deception := .unknown } : Act).abs1_152a s152aR1).established == false ∧
    (({ card with designSecured := .no } : Act).abs1_152a s152aR1).established == false ∧
    (({ card with instrument := .no } : Act).abs1_152a s152aR1).established == false ∧
    (({ card with intent := .no } : Act).abs1_152a s152aR1).established == false ∧
    (({ card with counterfeits := .no } : Act).abs1_152a s152aR1).established == false ∧
    (({ card with counterfeits := .no, falsifies := .yes } : Act).n1_152a s152aN1).established ∧
    (({ card with counterfeits := .no, fake := .yes, uses := .yes } : Act).n2_152a s152aN2).established ∧
    (({ card with counterfeits := .no, fake := .no, uses := .yes } : Act).n2_152a s152aN2).established == false ∧
    (({ card with commercial := .yes } : Act).abs3_152a s152aA3).established ∧
    (({ card with band := .yes } : Act).abs3_152a s152aA3).established ∧
    (card.abs3_152a s152aA3).established == false ∧
    (({ card with counterfeits := .no, aims := .yes, begun := .yes } : Act).attempt152a s152aA2).established ∧
    (({ card with counterfeits := .no, aims := .yes, begun := .yes, completed := .yes } : Act).attempt152a s152aA2).established == false ∧
    (card.abs4_152a s152aA4).established ∧
    (({ card with prepStamp := .yes, device := .yes } : Act).abs5_152a s152aA5).established ∧
    (({ card with prepStamp := .no } : Act).abs5_152a s152aA5).established == false ∧
    (({ card with guaranteeCard := .yes, guaranteePay := .yes } : Act).abs1_152b s152bA1).established ∧
    (({ card with guaranteeCard := .yes, guaranteePay := .yes } : Act).abs4_152b s152bA4).established ∧
    (card.abs1_152b s152bA1).established == false ∧
    (({ card with guaranteeCard := .yes, guaranteePay := .no } : Act).abs1_152b s152bA1).established == false ∧
    (({ card with guaranteeCard := .yes, guaranteePay := .yes, designSecured := .no } : Act).abs4_152b s152bA4).established == false ∧
    (({ card with guaranteeCard := .yes, guaranteePay := .yes, band := .yes } : Act).abs2_152b s152bA2).established ∧
    (({ card with guaranteeCard := .yes, guaranteePay := .yes } : Act).abs2_152b s152bA2).established == false ∧
    (({ card with guaranteeCard := .yes, guaranteePay := .yes, lesser := .yes } : Act).mild1_152b s152bA3a).established ∧
    (({ card with guaranteeCard := .yes, guaranteePay := .yes, commercial := .yes, lesser := .yes } : Act).mild2_152b s152bA3b).established ∧
    (({ card with guaranteeCard := .yes, guaranteePay := .yes, lesser := .no } : Act).mild1_152b s152bA3a).established == false ∧
    (({ card with guaranteeCard := .yes, guaranteePay := .yes, prepMoney := .yes } : Act).abs5_152b s152bA5).established ∧
    (({ card with guaranteeCard := .yes, guaranteePay := .yes, prepMoney := .no } : Act).abs5_152b s152bA5).established == false ∧
    sixMonthsToTen.valid ∧ oneToTen.valid ∧ twoYearsUp.valid := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Absicht des Inverkehrbringens, Gegenstand und Herkunft, Gewerbsmäßigkeit oder Bande, Rücktritt und minder schwerer Fall sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "146-make" "Die Täterin stellt Euro-Banknoten nach, um sie als echt in Verkehr zu bringen." maker,
  demo "146-no-aim" "Die Täterin stellt Banknoten nach, ohne sie in Verkehr bringen zu wollen." { maker with absCirc := .no },
  demo "146-falsify" "Die Täterin verfälscht Geld so, dass es höheren Wert vortäuscht." { maker with counterfeits := .no, falsifiesHigher := .yes },
  demo "146-procure" "Die Täterin verschafft sich Falschgeld, um es als echt zu verwenden." { maker with counterfeits := .no, obtains := .yes },
  demo "146-circulate" "Die Täterin bringt Falschgeld in Verkehr, das sie in Verbreitungsabsicht hergestellt hat." { passer with absCirc := .yes, earlier := .yes },
  demo "146-commercial" "Die Täterin fälscht gewerbsmäßig Geld." { maker with commercial := .yes },
  demo "146-band" "Der Täter fälscht als Mitglied einer Fälscherbande Geld." { maker with band := .yes },
  demo "146-less-serious" "Ein minder schwerer Fall der Geldfälschung." { maker with lesser := .yes },
  demo "146-less-serious-group" "Ein minder schwerer Fall der gewerbsmäßigen Geldfälschung." { maker with commercial := .yes, lesser := .yes },
  demo "147-pass" "Die Täterin gibt gutgläubig erhaltenes Falschgeld in Kenntnis der Fälschung weiter." passer,
  demo "147-forger" "Die Täterin hatte das Falschgeld selbst in Verbreitungsabsicht hergestellt." { passer with absCirc := .yes, earlier := .yes },
  demo "147-attempt" "Die Täterin setzt zum Weitergeben von Falschgeld an, es kommt nicht dazu." { passer with circulates := .no, aims := .yes, begun := .yes },
  demo "148-make" "Die Täterin stellt Briefmarken nach, um sie als echt zu verwenden." stampMaker,
  demo "148-no-aim" "Die Täterin stellt Briefmarken ohne Verwendungsabsicht nach." { stampMaker with absUse := .no },
  demo "148-procure" "Die Täterin verschafft sich falsche Briefmarken in Verwendungsabsicht." { stampMaker with counterfeits := .no, obtains := .yes },
  demo "148-use" "Die Täterin frankiert einen Brief mit falschen Briefmarken." { stampMaker with counterfeits := .no, absUse := .no, usedReal := .yes },
  demo "148-cancelled" "Die Täterin beseitigt den Entwertungsstempel und verwendet die Marke erneut." { stampMaker with usedStamp := .yes, cancelRemoved := .yes, usedValid := .yes },
  demo "148-not-removed" "Der Entwertungsstempel ist nicht beseitigt." { stampMaker with usedStamp := .yes, cancelRemoved := .no, usedValid := .yes },
  demo "148-attempt" "Die Täterin setzt zum Verwenden falscher Marken an." { stampMaker with counterfeits := .no, absUse := .no, aims := .yes, begun := .yes },
  demo "149-plates" "Der Täter verwahrt Druckplatten zur Fälschung von Banknoten." plates,
  demo "149-stamps" "Der Täter verwahrt Druckplatten zur Fälschung von Briefmarken." { plates with prepMoney := .no, prepStamp := .yes },
  demo "149-paper" "Der Täter verschafft sich Spezialpapier." { plates with device := .no, paper := .yes },
  demo "149-hologram" "Der Täter stellt Hologramme her." { plates with device := .no, hologram := .yes },
  demo "149-no-device" "Der Täter hat keine geeigneten Fälschungsmittel." { plates with device := .no },
  demo "149-withdrawal" "Der Täter gibt die Tat auf, wendet die Gefahr ab und liefert die Platten ab." { plates with voluntary := .yes, givesUp := .yes, dangerAverted := .yes, meansDisposed := .yes },
  demo "149-not-disposed" "Der Täter gibt die Tat auf, behält aber die Platten." { plates with voluntary := .yes, givesUp := .yes, dangerAverted := .yes, meansDisposed := .no },
  demo "149-effort" "Ein anderer verhindert die Tat, der Täter bemüht sich ernsthaft und liefert die Platten ab." { plates with thirdAverted := .yes, earnest := .yes, voluntary := .yes, meansDisposed := .yes },
  demo "150-confiscate" "Falschgeld und Druckplatten werden nach einer Straftat dieses Abschnitts eingezogen." plates,
  demo "150-no-offence" "Es ist keine Straftat nach diesem Abschnitt begangen worden." { plates with sectionOffence := .no },
  demo "151-share" "Eine besonders gesicherte Aktie wird nachgemacht." { maker with money := .no, secured := .yes, share := .yes },
  demo "151-unsecured" "Die Aktie ist nicht besonders gesichert." { maker with money := .no, secured := .no, share := .yes },
  demo "151-bond" "Eine besonders gesicherte Inhaberschuldverschreibung." { maker with secured := .yes, bond := .yes },
  demo "151-fund" "Ein besonders gesicherter Anteilschein." { maker with secured := .yes, fundUnit := .yes },
  demo "151-coupon" "Ein besonders gesicherter Zinsschein." { maker with secured := .yes, coupon := .yes },
  demo "151-cheque" "Ein besonders gesicherter Reisescheck." { maker with secured := .yes, travellerCheque := .yes },
  demo "152-foreign" "Die Täterin stellt Dollarnoten nach." { maker with domestic := .no, foreign := .yes },
  demo "152-domestic" "Die Täterin stellt inländisches Geld nach." maker,
  demo "152-unknown" "Die Herkunft des Geldes ist offen." { maker with domestic := .no, foreign := .unknown },
  demo "152a-make" "Der Täter fälscht eine Girokarte, um im Rechtsverkehr zu täuschen." card,
  demo "152a-no-deception" "Der Täter handelt ohne Täuschungszweck." { card with deception := .no },
  demo "152a-use" "Der Täter gebraucht eine falsche Zahlungskarte." { card with counterfeits := .no, fake := .yes, uses := .yes },
  demo "152a-commercial" "Der Täter fälscht gewerbsmäßig Zahlungskarten." { card with commercial := .yes },
  demo "152a-attempt" "Der Täter setzt zur Fälschung der Karte an." { card with counterfeits := .no, aims := .yes, begun := .yes },
  demo "152a-stamps" "Der Täter bereitet die Fälschung von Wertzeichen vor." { card with prepStamp := .yes, device := .yes },
  demo "152a-unsecured" "Die Karte ist nicht besonders gesichert." { card with designSecured := .no },
  demo "152b-credit-card" "Der Täter fälscht eine Kreditkarte." { card with guaranteeCard := .yes, guaranteePay := .yes },
  demo "152b-no-guarantee" "Die Karte ermöglicht keine garantierte Zahlung." { card with guaranteeCard := .yes, guaranteePay := .no },
  demo "152b-gang" "Der Täter fälscht als Bandenmitglied Kreditkarten." { card with guaranteeCard := .yes, guaranteePay := .yes, band := .yes },
  demo "152b-less-serious" "Ein minder schwerer Fall der Kartenfälschung." { card with guaranteeCard := .yes, guaranteePay := .yes, lesser := .yes },
  demo "152b-less-serious-gang" "Ein minder schwerer Fall der gewerbsmäßigen Kartenfälschung." { card with guaranteeCard := .yes, guaranteePay := .yes, commercial := .yes, lesser := .yes },
  demo "152b-unsecured" "Die Kreditkarte ist nicht besonders gesichert." { card with guaranteeCard := .yes, guaranteePay := .yes, designSecured := .no },
  demo "152b-prep" "Der Täter bereitet die Fälschung von Geld vor." { card with guaranteeCard := .yes, guaranteePay := .yes, prepMoney := .yes }
]

end Examples

def package : Package := ⟨"counterfeiting",
  "Geldfälschung, Wertzeichenfälschung, Vorbereitung, Einziehung, Wertpapiere, fremde Währungsgebiete und Fälschung von Zahlungskarten nach §§ 146 bis 152b StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.Counterfeiting
