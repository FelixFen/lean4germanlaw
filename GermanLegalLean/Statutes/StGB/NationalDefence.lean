import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.NationalDefence

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 106b
abbrev s106b1 := "stgb.106b.1.1.disturbing-a-legislative-body"
abbrev s106b2 := "stgb.106b.2.1.members-and-commissioners-exempt"
-- § 108f
abbrev s108f1 := "stgb.108f.1.1.taking-benefits-for-interests"
abbrev s108f1b := "stgb.108f.1.2.only-covered-members-and-status-breach"
abbrev s108f1n1 := "stgb.108f.1.2.1.representative-body-of-federation-or-land"
abbrev s108f1n2 := "stgb.108f.1.2.2.european-parliament"
abbrev s108f1n3 := "stgb.108f.1.2.3.international-parliamentary-assembly"
abbrev s108f2 := "stgb.108f.2.1.giving-benefits-for-interests"
abbrev s108f2b := "stgb.108f.2.2.only-with-status-breach"
abbrev s108f3a := "stgb.108f.3.1.exclusions-of-108e-4"
abbrev s108f3b := "stgb.108f.3.1.disqualification-of-108e-5"
-- § 109
abbrev s109a1 := "stgb.109.1.1.making-unfit-for-conscription"
abbrev s109a2 := "stgb.109.2.1.temporary-or-partial-unfitness"
abbrev s109a3 := "stgb.109.3.1.attempt-punishable"
-- § 109a
abbrev s109aa1 := "stgb.109a.1.1.evading-conscription-by-deception"
abbrev s109aa2 := "stgb.109a.2.1.attempt-punishable"
-- § 109d
abbrev s109d1a := "stgb.109d.1.1.fabricating-false-claims"
abbrev s109d1b := "stgb.109d.1.1.spreading-false-claims"
abbrev s109d1 := "stgb.109d.1.1.disruptive-propaganda-against-the-armed-forces"
abbrev s109d2 := "stgb.109d.2.1.attempt-punishable"
-- § 109e
abbrev s109e1 := "stgb.109e.1.1.sabotage-of-defence-means"
abbrev s109e2 := "stgb.109e.2.1.defective-manufacture-or-supply"
abbrev s109e3 := "stgb.109e.3.1.attempt-punishable"
abbrev s109e4 := "stgb.109e.4.1.especially-serious-cases"
abbrev s109e5 := "stgb.109e.5.1.causing-the-danger-without-knowledge"
-- § 109f
abbrev s109f1p := "stgb.109f.1.1.foreign-principal"
abbrev s109f1n1 := "stgb.109f.1.1.1.collecting-news"
abbrev s109f1n2 := "stgb.109f.1.1.2.running-an-intelligence-service"
abbrev s109f1n3 := "stgb.109f.1.1.3.recruiting-or-supporting"
abbrev s109f1 := "stgb.109f.1.1.security-endangering-intelligence-activity"
abbrev s109f1x := "stgb.109f.1.2.press-reporting-exempt"
abbrev s109f2 := "stgb.109f.2.1.attempt-punishable"
-- § 109g
abbrev s109g1 := "stgb.109g.1.1.endangering-images-of-military-objects"
abbrev s109g2 := "stgb.109g.2.1.aerial-photographs"
abbrev s109g3 := "stgb.109g.3.1.attempt-punishable"
abbrev s109g4 := "stgb.109g.4.1.passing-on-without-knowing-the-danger"
abbrev s109g4x := "stgb.109g.4.2.permission-excludes-punishment"
-- § 109h
abbrev s109h1 := "stgb.109h.1.1.recruiting-for-foreign-military-service"
abbrev s109h2 := "stgb.109h.2.1.attempt-punishable"
-- §§ 109i, 109k
abbrev s109i := "stgb.109i.1.disqualification-after-109e-or-109f"
abbrev s109k1 := "stgb.109k.1.1.confiscation-after-109d-to-109g"
abbrev s109k1n1 := "stgb.109k.1.1.1.objects-of-the-offence"
abbrev s109k1n2 := "stgb.109k.1.1.2.images-relating-to-109g"
abbrev s109k2 := "stgb.109k.2.1.third-party-confiscation-under-74a"
abbrev s109k3 := "stgb.109k.3.1.confiscation-in-the-interest-of-defence"

def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }
def span (lo hi : Nat) : Range := { minMonths := lo, maxMonths := hi }

structure Act where
  actor : String
  intent : Evidence := .yes
  attempted : Evidence := .no
  severeCase : Evidence := .no
  heavierProvision : Evidence := .no
  sentenceMonths : Nat := 0
  -- § 106b
  houseOrder : Evidence := .no
  violatesOrder : Evidence := .no
  hindersActivity : Evidence := .no
  exemptMember : Evidence := .no
  -- § 108f
  benefit : Evidence := .no
  quid : Evidence := .no
  mandateAction : Evidence := .no
  takes : Evidence := .no
  gives : Evidence := .no
  memberLegis : Evidence := .no
  memberEuropean : Evidence := .no
  memberInternational : Evidence := .no
  statusBreach : Evidence := .no
  conformsStatus : Evidence := .no
  politicalOffice : Evidence := .no
  partyDonation : Evidence := .no
  -- §§ 109, 109a
  forSelf : Evidence := .no
  forOther : Evidence := .no
  consent : Evidence := .no
  rendersUnfit : Evidence := .no
  temporaryUnfit : Evidence := .no
  cunning : Evidence := .no
  evadesService : Evidence := .no
  -- § 109d
  falseClaim : Evidence := .no
  capableOfDisturbing : Evidence := .no
  knowingFalse : Evidence := .no
  purposeToSpread : Evidence := .no
  spreads : Evidence := .no
  purposeToHinder : Evidence := .no
  -- § 109e
  defenceObject : Evidence := .no
  damages : Evidence := .no
  unauthorised : Evidence := .no
  endangers : Evidence := .no
  defective : Evidence := .no
  knowingDefect : Evidence := .no
  knowDanger : Evidence := .no
  negligentDanger : Evidence := .no
  -- § 109f
  foreignPrincipal : Evidence := .no
  collectsNews : Evidence := .no
  runsService : Evidence := .no
  recruitsOrSupports : Evidence := .no
  servesHostileAims : Evidence := .no
  pressReporting : Evidence := .no
  -- § 109g
  militaryObject : Evidence := .no
  makesImage : Evidence := .no
  letsPass : Evidence := .no
  aerialPhoto : Evidence := .no
  knowEndangers : Evidence := .no
  recklessDanger : Evidence := .no
  permission : Evidence := .no
  -- § 109h
  foreignPower : Evidence := .no
  german : Evidence := .no
  recruitsGerman : Evidence := .no
  deliversGerman : Evidence := .no
  -- § 109k
  usedObject : Evidence := .no
  imageOfOffence : Evidence := .no
  thirdParty74a : Evidence := .no
  defenceInterest : Evidence := .no
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

-- § 106b
def Act.order106b (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  f "Anordnung eines Gesetzgebungsorgans des Bundes oder eines Landes oder seines Präsidenten über Sicherheit und Ordnung im Gebäude oder auf dem Grundstück" h.houseOrder s,
  f "Verstoß gegen die Anordnung" h.violatesOrder s,
  f "Tätigkeit des Gesetzgebungsorgans gehindert oder gestört" h.hindersActivity s]
def Act.exempt106b (h : Act) (s : String) : Guard := f "Mitglied oder Beauftragter des betroffenen Organs oder der Regierung" h.exemptMember s
def Act.disturb106b (h : Act) : Guard := .all [h.order106b s106b1, .neg (h.exempt106b s106b1)]
def Act.exemption106b (h : Act) : Guard := .all [h.order106b s106b2, h.exempt106b s106b2]

-- § 108f
def Act.exchange108f (h : Act) (s : String) (act : Guard) : Guard := .all [f "Vorsatz" h.intent s,
  f "Vermögensvorteil" h.benefit s, act, f "Gegenleistung" h.quid s,
  f "Handlung oder Unterlassung zur Wahrnehmung von Interessen während des Mandats" h.mandateAction s,
  .neg (.any [f "Einklang mit den Vorschriften über die Rechtsstellung" h.conformsStatus s,
    f "Politisches Mandat oder politische Funktion" h.politicalOffice s,
    f "Nach dem Parteiengesetz zulässige Spende" h.partyDonation s])]
def Act.cover108f (h : Act) (s : String) : Guard := .any [
  f "Mitglied einer Volksvertretung des Bundes oder der Länder" h.memberLegis s,
  f "Mitglied des Europäischen Parlaments" h.memberEuropean s,
  f "Mitglied der parlamentarischen Versammlung einer internationalen Organisation" h.memberInternational s]
def Act.breach108f (h : Act) (s : String) : Guard :=
  f "Entgeltliche Interessenwahrnehmung verletzt die für die Rechtsstellung maßgeblichen Vorschriften" h.statusBreach s
def Act.take108f (h : Act) (s : String) : Guard := .all [
  h.exchange108f s (f "Fordern, Sich-versprechen-lassen oder Annehmen" h.takes s), h.cover108f s, h.breach108f s]
def Act.give108f (h : Act) (s : String) : Guard := .all [
  h.exchange108f s (f "Anbieten, Versprechen oder Gewähren" h.gives s), h.cover108f s, h.breach108f s]
def Act.excluded108f (h : Act) : Guard := .any [
  f "Einklang mit den Vorschriften über die Rechtsstellung" h.conformsStatus s108f3a,
  f "Politisches Mandat oder politische Funktion" h.politicalOffice s108f3a,
  f "Nach dem Parteiengesetz zulässige Spende" h.partyDonation s108f3a]
def Act.disqualify108f (h : Act) : Guard := .all [.any [h.take108f s108f3b, h.give108f s108f3b],
  Guard.check "Freiheitsstrafe von mindestens sechs Monaten" (6 ≤ h.sentenceMonths)]

-- §§ 109, 109a
def Act.who109 (h : Act) (s : String) : Guard := .any [f "Sich selbst" h.forSelf s,
  .all [f "Einen anderen" h.forOther s, f "Einwilligung des anderen" h.consent s]]
def Act.core109 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.who109 s,
  f "Zur Erfüllung der Wehrpflicht untauglich gemacht oder machen lassen" h.rendersUnfit s]
def Act.full109 (h : Act) : Guard := .all [h.core109 s109a1, .neg (f "Untauglichkeit nur für gewisse Zeit oder einzelne Verwendung" h.temporaryUnfit s109a1)]
def Act.partial109 (h : Act) : Guard := .all [h.core109 s109a2, f "Untauglichkeit nur für gewisse Zeit oder einzelne Verwendung" h.temporaryUnfit s109a2]
def Act.attempt109 (h : Act) : Guard := .all [f "Vorsatz" h.intent s109a3, h.who109 s109a3, f "Unmittelbares Ansetzen" h.attempted s109a3]
def Act.deceit109a (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  .any [f "Sich selbst" h.forSelf s, f "Einen anderen" h.forOther s],
  f "Arglistige, auf Täuschung berechnete Machenschaften" h.cunning s,
  f "Der Erfüllung der Wehrpflicht entzogen" h.evadesService s]
def Act.attempt109a (h : Act) : Guard := .all [f "Vorsatz" h.intent s109aa2,
  .any [f "Sich selbst" h.forSelf s109aa2, f "Einen anderen" h.forOther s109aa2],
  f "Arglistige, auf Täuschung berechnete Machenschaften" h.cunning s109aa2, f "Unmittelbares Ansetzen" h.attempted s109aa2]

-- § 109d
def Act.claim109d (h : Act) (s : String) : Guard := .all [
  f "Unwahre oder gröblich entstellte Behauptung tatsächlicher Art" h.falseClaim s,
  f "Verbreitung geeignet, die Tätigkeit der Bundeswehr zu stören" h.capableOfDisturbing s,
  f "Wider besseres Wissen beziehungsweise in Kenntnis der Unwahrheit" h.knowingFalse s]
def Act.make109d (h : Act) (s : String) : Guard := .all [h.claim109d s,
  f "Zum Zwecke der Verbreitung aufgestellt" h.purposeToSpread s]
def Act.spread109d (h : Act) (s : String) : Guard := .all [h.claim109d s,
  f "Verbreitet" h.spreads s, f "Um die Bundeswehr in der Erfüllung der Landesverteidigung zu behindern" h.purposeToHinder s]
def Act.prop109d (h : Act) : Guard := .any [h.make109d s109d1, h.spread109d s109d1]
def Act.attempt109d (h : Act) : Guard := .all [f "Vorsatz" h.intent s109d2, f "Unmittelbares Ansetzen" h.attempted s109d2,
  .any [h.make109d s109d2, h.spread109d s109d2]]

-- § 109e
def Act.object109e (h : Act) (s : String) : Guard :=
  f "Wehrmittel oder Einrichtung oder Anlage der Landesverteidigung oder des Zivilschutzes" h.defenceObject s
def Act.dmg109e (h : Act) (s : String) : Guard := .all [h.object109e s,
  f "Zerstört, beschädigt, verändert, unbrauchbar gemacht oder beseitigt" h.damages s, f "Unbefugt" h.unauthorised s]
def Act.def109e (h : Act) (s : String) : Guard := .all [h.object109e s,
  f "Fehlerhaft hergestellt oder geliefert" h.defective s, f "Wissentlich fehlerhaft" h.knowingDefect s]
def Act.danger109e (h : Act) (s : String) : Guard :=
  f "Gefahr für die Sicherheit der Bundesrepublik, die Schlagkraft der Truppe oder Menschenleben" h.endangers s
def Act.sabotage109e (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.dmg109e s, h.danger109e s]
def Act.defect109e (h : Act) (s : String) : Guard := .all [h.def109e s, h.danger109e s, f "Wissentlich Gefahr herbeigeführt" h.knowDanger s]
def Act.attempt109e (h : Act) : Guard := .all [f "Vorsatz" h.intent s109e3, f "Unmittelbares Ansetzen" h.attempted s109e3,
  .any [h.dmg109e s109e3, h.def109e s109e3]]
def Act.severe109e (h : Act) : Guard := .all [.any [h.sabotage109e s109e4, h.defect109e s109e4],
  f "Besonders schwerer Fall" h.severeCase s109e4]
def Act.lax109e (h : Act) : Guard := .all [h.danger109e s109e5,
  .any [.all [f "Vorsatz" h.intent s109e5, h.dmg109e s109e5, f "Fahrlässig Gefahr herbeigeführt" h.negligentDanger s109e5],
    .all [h.def109e s109e5, .neg (f "Wissentlich Gefahr herbeigeführt" h.knowDanger s109e5),
      f "Vorsätzlich oder fahrlässig Gefahr herbeigeführt" h.negligentDanger s109e5]],
  .neg (f "In anderen Vorschriften mit schwererer Strafe bedroht" h.heavierProvision s109e5)]

-- § 109f
def Act.principal109f (h : Act) (s : String) : Guard :=
  f "Für Dienststelle, Partei oder Vereinigung außerhalb des Geltungsbereichs, verbotene Vereinigung oder Mittelsmann" h.foreignPrincipal s
def Act.nr1109f (h : Act) (s : String) : Guard := f "Nachrichten über Angelegenheiten der Landesverteidigung gesammelt" h.collectsNews s
def Act.nr2109f (h : Act) (s : String) : Guard := f "Nachrichtendienst über Angelegenheiten der Landesverteidigung betrieben" h.runsService s
def Act.nr3109f (h : Act) (s : String) : Guard := f "Für eine dieser Tätigkeiten angeworben oder sie unterstützt" h.recruitsOrSupports s
def Act.acts109f (h : Act) (s : String) : Guard := .any [h.nr1109f s, h.nr2109f s, h.nr3109f s]
def Act.offence109f (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.principal109f s, h.acts109f s,
  f "Dient Bestrebungen gegen die Sicherheit der Bundesrepublik oder die Schlagkraft der Truppe" h.servesHostileAims s,
  .neg (f "In anderen Vorschriften mit schwererer Strafe bedroht" h.heavierProvision s),
  .neg (f "Übliche Presse- oder Funkberichterstattung" h.pressReporting s)]
def Act.press109f (h : Act) : Guard := .all [h.acts109f s109f1x, f "Übliche Presse- oder Funkberichterstattung" h.pressReporting s109f1x]
def Act.attempt109f (h : Act) : Guard := .all [f "Vorsatz" h.intent s109f2, f "Unmittelbares Ansetzen" h.attempted s109f2,
  h.principal109f s109f2, h.acts109f s109f2]

-- § 109g
def Act.obj109g (h : Act) (s : String) : Guard := f "Wehrmittel, militärische Einrichtung oder Anlage oder militärischer Vorgang" h.militaryObject s
def Act.pass109g (h : Act) (s : String) : Guard := f "An einen anderen gelangen lassen" h.letsPass s
def Act.img109g (h : Act) (s : String) : Guard := .any [f "Abbildung oder Beschreibung angefertigt" h.makesImage s, h.pass109g s]
def Act.knows109g (h : Act) (s : String) : Guard :=
  f "Wissentlich Sicherheit der Bundesrepublik oder Schlagkraft der Truppe gefährdet" h.knowEndangers s
def Act.offence109g1 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.obj109g s, h.img109g s, h.knows109g s]
def Act.aerial109g (h : Act) : Guard := .all [f "Vorsatz" h.intent s109g2,
  f "Lichtbildaufnahme von einem Luftfahrzeug aus" h.aerialPhoto s109g2, h.img109g s109g2, h.knows109g s109g2,
  .neg (h.offence109g1 s109g2)]
def Act.attempt109g (h : Act) : Guard := .all [f "Vorsatz" h.intent s109g3, f "Unmittelbares Ansetzen" h.attempted s109g3,
  .any [.all [h.obj109g s109g3, h.img109g s109g3], .all [f "Lichtbildaufnahme von einem Luftfahrzeug aus" h.aerialPhoto s109g3, h.img109g s109g3]]]
def Act.base109g4 (h : Act) (s : String) : Guard := .all [h.obj109g s, h.pass109g s,
  f "Gefahr nicht wissentlich, aber vorsätzlich oder leichtfertig herbeigeführt" h.recklessDanger s]
def Act.lax109g (h : Act) : Guard := .all [h.base109g4 s109g4, .neg (f "Erlaubnis der zuständigen Dienststelle" h.permission s109g4)]
def Act.permitted109g (h : Act) : Guard := .all [h.base109g4 s109g4x, f "Erlaubnis der zuständigen Dienststelle" h.permission s109g4x]

-- § 109h
def Act.core109h (h : Act) (s : String) (act : Guard) : Guard := .all [f "Vorsatz" h.intent s,
  f "Zugunsten einer ausländischen Macht" h.foreignPower s, f "Deutscher" h.german s,
  f "Wehrdienst in einer militärischen oder militärähnlichen Einrichtung" h.recruitsGerman s, act]
def Act.recruit109h (h : Act) : Guard := h.core109h s109h1 (.any [f "Anwerben" h.recruitsGerman s109h1, f "Werbern oder dem Wehrdienst zuführen" h.deliversGerman s109h1])
def Act.attempt109h (h : Act) : Guard := .all [h.core109h s109h2 (f "Unmittelbares Ansetzen" h.attempted s109h2)]

-- §§ 109i, 109k
def Act.crime109e (h : Act) (s : String) : Guard := .any [h.sabotage109e s, h.defect109e s, h.attempt109e, h.lax109e]
def Act.disqualify109i (h : Act) : Guard := .all [
  .any [h.crime109e s109i, h.offence109f s109i, h.attempt109f],
  Guard.check "Freiheitsstrafe von mindestens einem Jahr" (12 ≤ h.sentenceMonths)]
def Act.crime109dg (h : Act) : Guard := .any [h.prop109d, h.attempt109d, h.crime109e s109k1, h.offence109f s109k1,
  h.attempt109f, h.offence109g1 s109k1, h.aerial109g, h.attempt109g, h.lax109g]
def Act.confiscate (h : Act) : Guard := .all [h.crime109dg, f "Straftat nach den §§ 109d bis 109g begangen" .yes s109k1]
def Act.objects109k (h : Act) : Guard := .all [h.crime109dg, f "Gegenstand durch die Tat hervorgebracht oder zu ihrer Begehung oder Vorbereitung gebraucht oder bestimmt" h.usedObject s109k1n1]
def Act.images109k (h : Act) : Guard := .all [.any [h.offence109g1 s109k1n2, h.aerial109g, h.attempt109g, h.lax109g],
  f "Abbildung, Beschreibung oder Aufnahme, auf die sich die Straftat bezieht" h.imageOfOffence s109k1n2]
def Act.third109k (h : Act) : Guard := .all [h.objects109k, f "Voraussetzungen des § 74a" h.thirdParty74a s109k2]
def Act.interest109k (h : Act) : Guard := .all [.any [h.offence109g1 s109k3, h.aerial109g, h.attempt109g, h.lax109g],
  f "Abbildung, Beschreibung oder Aufnahme, auf die sich die Straftat bezieht" h.imageOfOffence s109k3,
  f "Interesse der Landesverteidigung erfordert die Einziehung" h.defenceInterest s109k3]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-106b-1" s106b1 (t "Störung der Tätigkeit eines Gesetzgebungsorgans" (upTo 12)) h.disturb106b,
   b "stgb-106b-2" s106b2 "Die Strafvorschrift gilt nicht für Mitglieder und Beauftragte" h.exemption106b,
   b "stgb-108f-1" s108f1 (t "Unzulässige Interessenwahrnehmung (Fordern, Annehmen)" (upTo 36)) (h.take108f s108f1),
   b "stgb-108f-1-2" s108f1b "Nur für die genannten Mandatsträger und bei Verletzung der Rechtsstellungsvorschriften" (.all [h.cover108f s108f1b, h.breach108f s108f1b]),
   b "stgb-108f-1-2-1" s108f1n1 "Mitglied einer Volksvertretung des Bundes oder der Länder" (f "Mitglied einer Volksvertretung des Bundes oder der Länder" h.memberLegis s108f1n1),
   b "stgb-108f-1-2-2" s108f1n2 "Mitglied des Europäischen Parlaments" (f "Mitglied des Europäischen Parlaments" h.memberEuropean s108f1n2),
   b "stgb-108f-1-2-3" s108f1n3 "Mitglied der parlamentarischen Versammlung einer internationalen Organisation" (f "Mitglied der parlamentarischen Versammlung einer internationalen Organisation" h.memberInternational s108f1n3),
   b "stgb-108f-2-1" s108f2 (t "Unzulässige Interessenwahrnehmung (Anbieten, Gewähren)" (upTo 36)) (h.give108f s108f2),
   b "stgb-108f-2-2" s108f2b "Nur bei Verletzung der Rechtsstellungsvorschriften" (h.breach108f s108f2b),
   b "stgb-108f-3-a" s108f3a "Kein ungerechtfertigter Vorteil: Einklang mit der Rechtsstellung, politisches Mandat, zulässige Spende" h.excluded108f,
   b "stgb-108f-3-b" s108f3b "Aberkennung der Wählbarkeit und des Wahl- und Stimmrechts möglich" h.disqualify108f,
   b "stgb-109-1" s109a1 (t "Wehrpflichtentziehung durch Verstümmelung" (span 3 60)) h.full109,
   b "stgb-109-2" s109a2 (t "Nur zeitweilige oder teilweise Untauglichkeit" (upTo 60)) h.partial109,
   b "stgb-109-3" s109a3 "Der Versuch ist strafbar" h.attempt109,
   b "stgb-109a-1" s109aa1 (t "Wehrpflichtentziehung durch Täuschung" (upTo 60)) (h.deceit109a s109aa1),
   b "stgb-109a-2" s109aa2 "Der Versuch ist strafbar" h.attempt109a,
   b "stgb-109d-1-a" s109d1a "Unwahre Behauptungen wider besseres Wissen zum Zwecke der Verbreitung aufgestellt" (h.make109d s109d1a),
   b "stgb-109d-1-b" s109d1b "Unwahre Behauptungen in Kenntnis der Unwahrheit verbreitet, um die Bundeswehr zu behindern" (h.spread109d s109d1b),
   b "stgb-109d-1" s109d1 (t "Störpropaganda gegen die Bundeswehr" (upTo 60)) h.prop109d,
   b "stgb-109d-2" s109d2 "Der Versuch ist strafbar" h.attempt109d,
   b "stgb-109e-1" s109e1 (t "Sabotagehandlung an Verteidigungsmitteln" (span 3 60)) (h.sabotage109e s109e1),
   b "stgb-109e-2" s109e2 (t "Fehlerhafte Herstellung oder Lieferung von Verteidigungsmitteln" (span 3 60)) (h.defect109e s109e2),
   b "stgb-109e-3" s109e3 "Der Versuch ist strafbar" h.attempt109e,
   b "stgb-109e-4" s109e4 (t "Besonders schwerer Fall der Sabotagehandlung" (span 12 120)) h.severe109e,
   b "stgb-109e-5" s109e5 (t "Herbeiführen der Gefahr ohne Wissentlichkeit" (upTo 60)) h.lax109e,
   b "stgb-109f-1-p" s109f1p "Handeln für eine Stelle außerhalb des Geltungsbereichs, eine verbotene Vereinigung oder einen Mittelsmann" (h.principal109f s109f1p),
   b "stgb-109f-1-1" s109f1n1 "Nachrichten über Angelegenheiten der Landesverteidigung sammeln" (h.nr1109f s109f1n1),
   b "stgb-109f-1-2" s109f1n2 "Nachrichtendienst betreiben" (h.nr2109f s109f1n2),
   b "stgb-109f-1-3" s109f1n3 "Für eine dieser Tätigkeiten anwerben oder sie unterstützen" (h.nr3109f s109f1n3),
   b "stgb-109f-1" s109f1 (t "Sicherheitsgefährdender Nachrichtendienst" (upTo 60)) (h.offence109f s109f1),
   b "stgb-109f-1-x" s109f1x "Übliche Presse- oder Funkberichterstattung ist ausgenommen" h.press109f,
   b "stgb-109f-2" s109f2 "Der Versuch ist strafbar" h.attempt109f,
   b "stgb-109g-1" s109g1 (t "Sicherheitsgefährdendes Abbilden" (upTo 60)) (h.offence109g1 s109g1),
   b "stgb-109g-2" s109g2 (t "Lichtbildaufnahmen vom Luftfahrzeug aus" (upTo 24)) h.aerial109g,
   b "stgb-109g-3" s109g3 "Der Versuch ist strafbar" h.attempt109g,
   b "stgb-109g-4-1" s109g4 (t "Gefahr nicht wissentlich herbeigeführt" (upTo 24)) h.lax109g,
   b "stgb-109g-4-2" s109g4x "Nicht strafbar mit Erlaubnis der zuständigen Dienststelle" h.permitted109g,
   b "stgb-109h-1" s109h1 (t "Anwerben für fremden Wehrdienst" (span 3 60)) h.recruit109h,
   b "stgb-109h-2" s109h2 "Der Versuch ist strafbar" h.attempt109h,
   b "stgb-109i" s109i "Aberkennung von Amtsfähigkeit, Wählbarkeit und Wahl- und Stimmrecht möglich" h.disqualify109i,
   b "stgb-109k-1" s109k1 "Einziehung nach den §§ 109d bis 109g möglich" h.confiscate,
   b "stgb-109k-1-1" s109k1n1 "Einziehbar: Gegenstände, die durch die Tat hervorgebracht oder zu ihrer Begehung gebraucht wurden" h.objects109k,
   b "stgb-109k-1-2" s109k1n2 "Einziehbar: Abbildungen, Beschreibungen und Aufnahmen nach § 109g" h.images109k,
   b "stgb-109k-2" s109k2 "Einziehung auch gegenüber Dritten nach § 74a" h.third109k,
   b "stgb-109k-3" s109k3 "Einziehung der Abbildungen im Interesse der Landesverteidigung, auch bei schuldlosem Täter" h.interest109k]

namespace Examples

def house : Act := { actor := "Anna Meier", houseOrder := .yes, violatesOrder := .yes, hindersActivity := .yes }
def mpTake : Act := { actor := "Bernd Kohl", benefit := .yes, quid := .yes, mandateAction := .yes, takes := .yes, memberLegis := .yes, statusBreach := .yes }
def mpGive : Act := { mpTake with actor := "Carla Voss", takes := .no, gives := .yes }
def mutil : Act := { actor := "Dirk Wolf", forSelf := .yes, rendersUnfit := .yes }
def trick : Act := { actor := "Eva Lang", forSelf := .yes, cunning := .yes, evadesService := .yes }
def prop : Act := { actor := "Finn Ruf", falseClaim := .yes, capableOfDisturbing := .yes, knowingFalse := .yes, purposeToSpread := .yes }
def spreadP : Act := { prop with actor := "Gisela Roth", purposeToSpread := .no, spreads := .yes, purposeToHinder := .yes }
def sabo : Act := { actor := "Hugo Berg", defenceObject := .yes, damages := .yes, unauthorised := .yes, endangers := .yes }
def defect : Act := { actor := "Ida Lenz", defenceObject := .yes, defective := .yes, knowingDefect := .yes, endangers := .yes, knowDanger := .yes }
def spy : Act := { actor := "Jan Krug", foreignPrincipal := .yes, collectsNews := .yes, servesHostileAims := .yes }
def image : Act := { actor := "Kira Dahl", militaryObject := .yes, makesImage := .yes, knowEndangers := .yes }
def recruit : Act := { actor := "Lutz Hahn", foreignPower := .yes, german := .yes, recruitsGerman := .yes }

theorem house_order_and_mandate_interest_need_every_element :
    house.disturb106b.established ∧ ({ house with exemptMember := .yes } : Act).exemption106b.established ∧
    (({ house with exemptMember := .yes } : Act).disturb106b).established false ∧
    (({ house with hindersActivity := .no } : Act).disturb106b).established false ∧
    (({ house with violatesOrder := .no } : Act).disturb106b).established false ∧
    (mpTake.take108f s108f1).established ∧ (mpGive.give108f s108f2).established ∧
    ({ mpTake with sentenceMonths := 6 } : Act).disqualify108f.established ∧
    (({ mpTake with memberLegis := .no } : Act).take108f s108f1).established false ∧
    (({ mpTake with statusBreach := .no } : Act).take108f s108f1).established false ∧
    (({ mpTake with partyDonation := .yes } : Act).take108f s108f1).established false ∧
    (({ mpTake with quid := .no } : Act).take108f s108f1).established false ∧
    (({ mpGive with gives := .no } : Act).give108f s108f2).established false ∧
    ({ mpTake with sentenceMonths := 5 } : Act).disqualify108f.established false ∧
    ({ mpTake with partyDonation := .yes, sentenceMonths := 6 } : Act).excluded108f.established := by
  decide +kernel

theorem conscription_evasion_needs_unfitness_or_cunning_for_oneself_or_with_consent :
    mutil.full109.established ∧ ({ mutil with temporaryUnfit := .yes } : Act).partial109.established ∧
    ({ mutil with forSelf := .no, forOther := .yes, consent := .yes } : Act).full109.established ∧
    ({ mutil with attempted := .yes, rendersUnfit := .no } : Act).attempt109.established ∧
    (trick.deceit109a s109aa1).established ∧ ({ trick with attempted := .yes, evadesService := .no } : Act).attempt109a.established ∧
    ({ mutil with temporaryUnfit := .yes } : Act).full109.established false ∧
    mutil.partial109.established false ∧
    ({ mutil with forSelf := .no, forOther := .yes } : Act).full109.established false ∧
    ({ mutil with rendersUnfit := .no } : Act).full109.established false ∧
    (({ trick with cunning := .no } : Act).deceit109a s109aa1).established false ∧
    (({ trick with evadesService := .no } : Act).deceit109a s109aa1).established false := by
  decide +kernel

theorem propaganda_and_sabotage_need_knowledge_danger_and_no_authority :
    prop.prop109d.established ∧ spreadP.prop109d.established ∧
    ({ prop with attempted := .yes, purposeToSpread := .no, spreads := .yes, purposeToHinder := .yes } : Act).attempt109d.established ∧
    (({ prop with knowingFalse := .no } : Act).prop109d).established false ∧
    (({ prop with capableOfDisturbing := .no } : Act).prop109d).established false ∧
    (({ prop with purposeToSpread := .no } : Act).prop109d).established false ∧
    (({ spreadP with purposeToHinder := .no } : Act).prop109d).established false ∧
    (sabo.sabotage109e s109e1).established ∧ (defect.defect109e s109e2).established ∧
    ({ sabo with severeCase := .yes } : Act).severe109e.established ∧
    ({ sabo with knowDanger := .no, negligentDanger := .yes, intent := .yes } : Act).lax109e.established ∧
    (({ sabo with unauthorised := .no } : Act).sabotage109e s109e1).established false ∧
    (({ sabo with endangers := .no } : Act).sabotage109e s109e1).established false ∧
    (({ sabo with defenceObject := .no } : Act).sabotage109e s109e1).established false ∧
    (({ defect with knowDanger := .no } : Act).defect109e s109e2).established false ∧
    sabo.severe109e.established false ∧
    ({ sabo with negligentDanger := .yes, heavierProvision := .yes } : Act).lax109e.established false := by
  decide +kernel

theorem espionage_imaging_and_recruiting_need_principal_knowledge_and_no_permission :
    (spy.offence109f s109f1).established ∧ ({ spy with pressReporting := .yes } : Act).press109f.established ∧
    (image.offence109g1 s109g1).established ∧
    ({ image with makesImage := .no, aerialPhoto := .yes, militaryObject := .no, letsPass := .yes } : Act).aerial109g.established ∧
    ({ image with knowEndangers := .no, letsPass := .yes, recklessDanger := .yes } : Act).lax109g.established ∧
    ({ image with knowEndangers := .no, letsPass := .yes, recklessDanger := .yes, permission := .yes } : Act).permitted109g.established ∧
    recruit.recruit109h.established ∧
    (({ spy with foreignPrincipal := .no } : Act).offence109f s109f1).established false ∧
    (({ spy with servesHostileAims := .no } : Act).offence109f s109f1).established false ∧
    (({ spy with pressReporting := .yes } : Act).offence109f s109f1).established false ∧
    (({ spy with heavierProvision := .yes } : Act).offence109f s109f1).established false ∧
    (({ image with knowEndangers := .no } : Act).offence109g1 s109g1).established false ∧
    ({ image with knowEndangers := .no, letsPass := .yes, recklessDanger := .yes, permission := .yes } : Act).lax109g.established false ∧
    ({ recruit with foreignPower := .no } : Act).recruit109h.established false ∧
    ({ recruit with german := .no } : Act).recruit109h.established false := by
  decide +kernel

theorem consequences_need_listed_offence_sentence_and_the_object_link :
    ({ sabo with sentenceMonths := 12 } : Act).disqualify109i.established ∧
    ({ spy with sentenceMonths := 12 } : Act).disqualify109i.established ∧
    ({ sabo with sentenceMonths := 11 } : Act).disqualify109i.established false ∧
    ({ image with sentenceMonths := 24 } : Act).disqualify109i.established false ∧
    ({ prop with sentenceMonths := 24 } : Act).disqualify109i.established false ∧
    ({ prop with usedObject := .yes } : Act).objects109k.established ∧
    ({ image with imageOfOffence := .yes } : Act).images109k.established ∧
    ({ image with imageOfOffence := .yes, defenceInterest := .yes } : Act).interest109k.established ∧
    ({ spy with usedObject := .yes, thirdParty74a := .yes } : Act).third109k.established ∧
    ({ mutil with usedObject := .yes } : Act).objects109k.established false ∧
    ({ spy with imageOfOffence := .yes } : Act).images109k.established false ∧
    ({ image with imageOfOffence := .yes } : Act).interest109k.established false ∧
    ({ spy with usedObject := .yes } : Act).third109k.established false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Wissentlichkeit, Leichtfertigkeit, Rechtswidrigkeit, Gefährdung, Zugehörigkeit zu den geschützten Gegenständen und Personen, besonders schwere Fälle, die verhängte Strafe sowie die Voraussetzungen der Einziehung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "106b-disturbance" "Ein Besucher missachtet die Anordnung der Landtagspräsidentin und stört die Plenarsitzung." house,
  demo "106b-member" "Ein Abgeordneter des Landtags verstößt gegen die Hausordnung, für ihn gilt die Strafvorschrift nicht." { house with exemptMember := .yes },
  demo "106b-no-disruption" "Der Besucher verstößt gegen die Anordnung, die Sitzung wird aber nicht gestört." { house with hindersActivity := .no },
  demo "108f-take" "Ein Landtagsabgeordneter lässt sich Geld für Interessenvertretung versprechen, was gegen das Abgeordnetengesetz verstößt." mpTake,
  demo "108f-give" "Ein Unternehmer bietet einem Landtagsabgeordneten Geld für Interessenvertretung an." mpGive,
  demo "108f-european" "Ein Mitglied des Europäischen Parlaments nimmt Geld für Interessenvertretung an." { mpTake with memberLegis := .no, memberEuropean := .yes },
  demo "108f-international" "Ein Mitglied einer parlamentarischen Versammlung einer internationalen Organisation nimmt Geld für Interessenvertretung an." { mpTake with memberLegis := .no, memberInternational := .yes },
  demo "108f-donation" "Die Zuwendung ist eine nach dem Parteiengesetz zulässige Spende." { mpTake with partyDonation := .yes },
  demo "108f-conforming" "Die Annahme steht im Einklang mit den Vorschriften über die Rechtsstellung des Mitglieds." { mpTake with conformsStatus := .yes },
  demo "108f-no-breach" "Die entgeltliche Interessenwahrnehmung verletzt keine Vorschrift über die Rechtsstellung." { mpTake with statusBreach := .no },
  demo "108f-no-member" "Der Empfänger ist kein Mitglied der genannten Gremien." { mpTake with memberLegis := .no },
  demo "108f-disqualify" "Der Abgeordnete wird zu sechs Monaten Freiheitsstrafe verurteilt." { mpTake with sentenceMonths := 6 },
  demo "109-total" "Ein Wehrpflichtiger verstümmelt sich, damit er nicht dienen muss." mutil,
  demo "109-partial" "Ein Wehrpflichtiger macht sich nur für eine einzelne Verwendung untauglich." { mutil with temporaryUnfit := .yes },
  demo "109-consent" "Ein Arzt verstümmelt mit Einwilligung einen anderen, damit er untauglich wird." { mutil with forSelf := .no, forOther := .yes, consent := .yes },
  demo "109-attempt" "Der Wehrpflichtige beginnt die Verstümmelung, bricht aber ab." { mutil with attempted := .yes, rendersUnfit := .no },
  demo "109-no-consent" "Der andere hat nicht eingewilligt." { mutil with forSelf := .no, forOther := .yes },
  demo "109a-cunning" "Ein Wehrpflichtiger täuscht eine Krankheit vor und entzieht sich dem Dienst." trick,
  demo "109a-attempt" "Der Wehrpflichtige setzt zur Täuschung an, der Arzt durchschaut sie." { trick with attempted := .yes, evadesService := .no },
  demo "109a-no-cunning" "Der Wehrpflichtige legt ein echtes Attest vor." { trick with cunning := .no },
  demo "109d-make" "Der Täter erfindet wider besseres Wissen einen Skandal bei der Bundeswehr, um ihn zu verbreiten." prop,
  demo "109d-spread" "Der Täter verbreitet in Kenntnis der Unwahrheit erfundene Meldungen, um die Bundeswehr zu behindern." spreadP,
  demo "109d-attempt" "Der Täter setzt zur Verbreitung der Meldungen an." { prop with attempted := .yes, purposeToSpread := .no, spreads := .yes, purposeToHinder := .yes },
  demo "109d-good-faith" "Der Täter hält die Behauptung für wahr." { prop with knowingFalse := .no },
  demo "109e-sabotage" "Der Täter zerstört unbefugt Radaranlagen und gefährdet die Schlagkraft der Truppe." sabo,
  demo "109e-defect" "Ein Zulieferer liefert wissentlich fehlerhafte Munition und gefährdet wissentlich Menschenleben." defect,
  demo "109e-attempt" "Der Täter setzt zur Zerstörung der Anlage an, es kommt nicht zur Gefahr." { sabo with attempted := .yes, endangers := .no },
  demo "109e-severe" "Die Sabotage ist ein besonders schwerer Fall." { sabo with severeCase := .yes },
  demo "109e-negligent" "Der Täter beschädigt unbefugt eine Anlage und gefährdet fahrlässig die Truppe." { sabo with negligentDanger := .yes },
  demo "109e-authorised" "Der Täter handelt befugt." { sabo with unauthorised := .no },
  demo "109e-no-danger" "Die Beschädigung bleibt folgenlos." { sabo with endangers := .no },
  demo "109f-collect" "Ein Agent sammelt für einen fremden Dienst Nachrichten über die Landesverteidigung." spy,
  demo "109f-service" "Ein Agent betreibt für einen fremden Dienst einen Nachrichtendienst." { spy with collectsNews := .no, runsService := .yes },
  demo "109f-recruit" "Ein Agent unterstützt die Tätigkeit des fremden Dienstes." { spy with collectsNews := .no, recruitsOrSupports := .yes },
  demo "109f-press" "Eine Journalistin berichtet im Rahmen der üblichen Berichterstattung." { spy with pressReporting := .yes },
  demo "109f-attempt" "Der Agent setzt zum Sammeln von Nachrichten an." { spy with collectsNews := .no, attempted := .yes, runsService := .yes },
  demo "109f-no-principal" "Der Täter handelt für kein fremdes Organ." { spy with foreignPrincipal := .no },
  demo "109f-sentence" "Der Agent wird zu einem Jahr Freiheitsstrafe verurteilt." { spy with sentenceMonths := 12 },
  demo "109g-photo" "Ein Fotograf fotografiert wissentlich eine Kaserne und gefährdet die Schlagkraft der Truppe." image,
  demo "109g-aerial" "Aus einem Flugzeug werden militärische Anlagen wissentlich fotografiert." { image with makesImage := .no, militaryObject := .no, aerialPhoto := .yes, letsPass := .yes },
  demo "109g-attempt" "Der Fotograf setzt zum Fotografieren an." { image with attempted := .yes, knowEndangers := .no },
  demo "109g-reckless" "Ein Täter gibt Fotos weiter und gefährdet leichtfertig die Sicherheit." { image with knowEndangers := .no, letsPass := .yes, recklessDanger := .yes },
  demo "109g-permitted" "Die zuständige Dienststelle hat das Weitergeben erlaubt." { image with knowEndangers := .no, letsPass := .yes, recklessDanger := .yes, permission := .yes },
  demo "109g-no-knowledge" "Der Fotograf weiß nicht, dass er die Sicherheit gefährdet." { image with knowEndangers := .no },
  demo "109h-recruit" "Ein Werber wirbt zugunsten einer fremden Macht einen Deutschen für deren Streitkräfte an." recruit,
  demo "109h-deliver" "Ein Täter führt einen Deutschen den Werbern einer fremden Macht zu." { recruit with recruitsGerman := .yes, deliversGerman := .yes },
  demo "109h-attempt" "Der Werber setzt zur Anwerbung an." { recruit with attempted := .yes },
  demo "109h-no-power" "Es steht keine ausländische Macht dahinter." { recruit with foreignPower := .no },
  demo "109h-foreigner" "Der Angeworbene ist kein Deutscher." { recruit with german := .no },
  demo "109i-sabotage" "Der Saboteur wird zu einem Jahr Freiheitsstrafe verurteilt." { sabo with sentenceMonths := 12 },
  demo "109i-short" "Der Saboteur wird zu elf Monaten verurteilt." { sabo with sentenceMonths := 11 },
  demo "109i-other-offence" "Der Fotograf wird zu zwei Jahren verurteilt." { image with sentenceMonths := 24 },
  demo "109k-objects" "Der Verbreiter von Propaganda hat einen Laptop benutzt, der eingezogen werden kann." { prop with usedObject := .yes },
  demo "109k-images" "Die Fotos der Kaserne können eingezogen werden." { image with imageOfOffence := .yes },
  demo "109k-third" "Das Gerät gehört einem Dritten, dessen Einziehung § 74a zulässt." { spy with usedObject := .yes, thirdParty74a := .yes },
  demo "109k-interest" "Die Fotos werden im Interesse der Landesverteidigung eingezogen." { image with imageOfOffence := .yes, defenceInterest := .yes },
  demo "109k-no-offence" "Es liegt keine Straftat nach §§ 109d bis 109g vor." { mutil with usedObject := .yes }
]

end Examples

def package : Package := ⟨"national-defence",
  "Straftaten gegen die Landesverteidigung nach §§ 106b, 108f und 109 bis 109k StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.NationalDefence
