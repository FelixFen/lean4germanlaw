import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.WEG.BeschlussklagenFristen

open BGB (Branch Package PackageCase)

abbrev generalVenueSource := "weg.43.1.allgemeiner-gerichtsstand-beim-grundstueck"
abbrev exclusiveVenueSource := "weg.43.2.ausschliessliche-zustaendigkeit"
abbrev annulmentSource := "weg.44.1.anfechtungs-und-nichtigkeitsklage"
abbrev substitutionSource := "weg.44.1.beschlussersetzungsklage"
abbrev againstCommunitySource := "weg.44.2.klagen-gegen-die-gemeinschaft"
abbrev judgmentEffectSource := "weg.44.3.urteilswirkung-fuer-und-gegen-alle"
abbrev interventionCostSource := "weg.44.4.nebenintervention-geboten-kosten"
abbrev filingPeriodSource := "weg.45.1.anfechtungsfrist-ein-und-zwei-monate"
abbrev zpoPeriodSource := "weg.45.1.zpo-fristvorschriften-entsprechend"
abbrev dispositionSource := "weg.46.1.veraeusserung-vor-15-januar-1994-wirksam"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## § 43 Zuständigkeit -/

structure Zustaendigkeit where
  bezeichnung : String := ""
  grundstueckImBezirkDesGerichts : Evidence := .unknown
  fallNachAbsatzZwei : Evidence := .unknown
  deriving Repr

def Zustaendigkeit.generalVenue (z : Zustaendigkeit) : Guard := .all [
  .check "Der Sachverhalt ist bezeichnet" !z.bezeichnung.isEmpty,
  fact generalVenueSource "Die Gemeinschaft hat ihren allgemeinen Gerichtsstand bei dem Gericht, in dessen Bezirk das Grundstück liegt" z.grundstueckImBezirkDesGerichts]

def Zustaendigkeit.exclusiveVenue (z : Zustaendigkeit) : Guard := .all [
  .check "Der Sachverhalt ist bezeichnet" !z.bezeichnung.isEmpty,
  fact exclusiveVenueSource "Das angerufene Gericht ist das Gericht, in dessen Bezirk das Grundstück liegt" z.grundstueckImBezirkDesGerichts,
  fact exclusiveVenueSource "Die Streitigkeit fällt unter Absatz 2 Nummer 1 bis 4" z.fallNachAbsatzZwei]

def Zustaendigkeit.findings (z : Zustaendigkeit) : List (Branch String) :=
  [⟨"weg-43-1-general-venue", [generalVenueSource], z.bezeichnung,
     "Die Gemeinschaft hat ihren allgemeinen Gerichtsstand bei dem Gericht, in dessen Bezirk das Grundstück liegt", z.generalVenue, none⟩,
   ⟨"weg-43-2-exclusive-venue", [exclusiveVenueSource], z.bezeichnung,
     "Das Gericht, in dessen Bezirk das Grundstück liegt, ist ausschließlich zuständig", z.exclusiveVenue, none⟩]

/-! ## § 44 Beschlussklagen -/

structure Beschlussklage where
  bezeichnung : String := ""
  klaegerIstWohnungseigentuemer : Evidence := .unknown
  beschlussGefasst : Evidence := .unknown
  unterbliebeneNotwendigeBeschlussfassung : Evidence := .unknown
  klageGegenGemeinschaftGerichtet : Evidence := .unknown
  urteilErgangen : Evidence := .unknown
  nebeninterventionKostenVerursacht : Evidence := .unknown
  nebeninterventionGeboten : Evidence := .unknown
  deriving Repr

def Beschlussklage.anfechtungUndNichtigkeit (b : Beschlussklage) : Guard := .all [
  .check "Die Klage ist bezeichnet" !b.bezeichnung.isEmpty,
  fact annulmentSource "Die Klage ist Klage eines Wohnungseigentümers auf Ungültigerklärung oder Feststellung der Nichtigkeit eines Beschlusses" b.klaegerIstWohnungseigentuemer,
  fact annulmentSource "Ein Beschluss der Gemeinschaft liegt vor" b.beschlussGefasst]

def Beschlussklage.beschlussersetzung (b : Beschlussklage) : Guard := .all [
  .check "Die Klage ist bezeichnet" !b.bezeichnung.isEmpty,
  fact substitutionSource "Die Klage ist Klage eines Wohnungseigentümers auf Fassung eines unterbliebenen Beschlusses" b.klaegerIstWohnungseigentuemer,
  fact substitutionSource "Eine notwendige Beschlussfassung ist unterblieben" b.unterbliebeneNotwendigeBeschlussfassung]

def Beschlussklage.gegenGemeinschaft (b : Beschlussklage) : Guard := .all [
  .check "Die Klage ist bezeichnet" !b.bezeichnung.isEmpty,
  fact againstCommunitySource "Die Klage ist gegen die Gemeinschaft der Wohnungseigentümer gerichtet" b.klageGegenGemeinschaftGerichtet]

def Beschlussklage.urteilswirkung (b : Beschlussklage) : Guard := .all [
  .check "Die Klage ist bezeichnet" !b.bezeichnung.isEmpty,
  fact judgmentEffectSource "In der Beschlussklage ist ein Urteil ergangen" b.urteilErgangen]

def Beschlussklage.nebeninterventionskosten (b : Beschlussklage) : Guard := .all [
  .check "Die Klage ist bezeichnet" !b.bezeichnung.isEmpty,
  fact interventionCostSource "Die Kosten sind durch eine Nebenintervention verursacht" b.nebeninterventionKostenVerursacht,
  fact interventionCostSource "Die Nebenintervention war geboten" b.nebeninterventionGeboten]

def Beschlussklage.findings (b : Beschlussklage) : List (Branch String) :=
  [⟨"weg-44-1-annulment", [annulmentSource], b.bezeichnung,
     "Das Gericht kann den Beschluss für ungültig erklären oder seine Nichtigkeit feststellen", b.anfechtungUndNichtigkeit, none⟩,
   ⟨"weg-44-1-substitution", [substitutionSource], b.bezeichnung,
     "Das Gericht kann den unterbliebenen Beschluss fassen", b.beschlussersetzung, none⟩,
   ⟨"weg-44-2-against-community", [againstCommunitySource], b.bezeichnung,
     "Die Klage ist gegen die Gemeinschaft der Wohnungseigentümer zu richten", b.gegenGemeinschaft, none⟩,
   ⟨"weg-44-3-judgment-effect", [judgmentEffectSource], b.bezeichnung,
     "Das Urteil wirkt für und gegen alle Wohnungseigentümer, auch wenn sie nicht Partei sind", b.urteilswirkung, none⟩,
   ⟨"weg-44-4-intervention-costs", [interventionCostSource], b.bezeichnung,
     "Die Kosten einer gebotenen Nebenintervention gelten als notwendig zur zweckentsprechenden Rechtsverteidigung", b.nebeninterventionskosten, none⟩]

/-! ## § 45 Fristen der Anfechtungsklage -/

/-- Die Monatsabstände ab Beschlussfassung sind festgestellt. Die kalendarische
    Fristberechnung (insbesondere §§ 187–193 BGB, §§ 233–238 ZPO) ist Prämisse. -/
structure Anfechtungsfrist where
  bezeichnung : String := ""
  monateBisErhebung : Nat := 0
  monateBisBegruendung : Nat := 0
  zpoFristvorschriftenEntsprechend : Evidence := .unknown
  deriving Repr

def Anfechtungsfrist.fristgerecht (f : Anfechtungsfrist) : Guard := .all [
  .check "Die Anfechtungsklage ist bezeichnet" !f.bezeichnung.isEmpty,
  .check "Die Klage wurde innerhalb eines Monats nach der Beschlussfassung erhoben" (f.monateBisErhebung <= 1),
  .check "Die Klage wurde innerhalb zweier Monate nach der Beschlussfassung begründet" (f.monateBisBegruendung <= 2)]

def Anfechtungsfrist.zpoGeltung (f : Anfechtungsfrist) : Guard := .all [
  .check "Die Anfechtungsklage ist bezeichnet" !f.bezeichnung.isEmpty,
  fact zpoPeriodSource "Die §§ 233 bis 238 der Zivilprozessordnung gelten entsprechend" f.zpoFristvorschriftenEntsprechend]

def Anfechtungsfrist.findings (f : Anfechtungsfrist) : List (Branch String) :=
  [⟨"weg-45-1-deadlines-met", [filingPeriodSource], f.bezeichnung,
     "Die Anfechtungsklage ist innerhalb eines Monats erhoben und innerhalb zweier Monate begründet worden", f.fristgerecht, none⟩,
   ⟨"weg-45-1-zpo-periods", [zpoPeriodSource], f.bezeichnung,
     "Die §§ 233 bis 238 der Zivilprozessordnung gelten entsprechend", f.zpoGeltung, none⟩]

/-! ## § 46 Veräußerung ohne erforderliche Zustimmung -/

/-- Eintragungsdatum als festgestellte Nat-Felder; Eintragungsart, erstmalige
    Veräußerung und Fehlen einer entgegenstehenden Entscheidung sind Evidence. -/
structure Veraeusserung where
  bezeichnung : String := ""
  eintragungsJahr : Nat := 0
  eintragungsMonat : Nat := 0
  eintragungsTag : Nat := 0
  erforderlicheZustimmungFehlt : Evidence := .unknown
  eintragungVorgenommen : Evidence := .unknown
  erstmaligeVeraeusserung : Evidence := .unknown
  entgegenstehendeRechtskraeftigeEntscheidung : Evidence := .unknown
  deriving Repr

def Veraeusserung.wirksamOhneZustimmung (v : Veraeusserung) : Guard := .all [
  .check "Die Veräußerung ist bezeichnet" !v.bezeichnung.isEmpty,
  fact dispositionSource "Eine nach § 12 erforderliche Zustimmung fehlt" v.erforderlicheZustimmungFehlt,
  fact dispositionSource "Die Eintragung der Veräußerung oder einer Auflassungsvormerkung in das Grundbuch ist erfolgt" v.eintragungVorgenommen,
  .check "Die Eintragung erfolgte vor dem 15. Januar 1994" ((v.eintragungsJahr < 1994) || (v.eintragungsJahr == 1994 && v.eintragungsMonat == 1 && v.eintragungsTag < 15)),
  fact dispositionSource "Es handelt sich um die erstmalige Veräußerung dieses Wohnungseigentums nach seiner Begründung" v.erstmaligeVeraeusserung,
  .deny (fact dispositionSource "Eine rechtskräftige gerichtliche Entscheidung steht entgegen" v.entgegenstehendeRechtskraeftigeEntscheidung)]

def Veraeusserung.findings (v : Veraeusserung) : List (Branch String) :=
  [⟨"weg-46-1-valid-despite-missing-consent", [dispositionSource], v.bezeichnung,
     "Die Veräußerung und das zugrundeliegende Verpflichtungsgeschäft sind wirksam", v.wirksamOhneZustimmung, none⟩]

namespace Examples

def venueAtProperty : Zustaendigkeit :=
  { bezeichnung := "Beschlussklage bei dem Gericht am Grundstücksort"
    grundstueckImBezirkDesGerichts := .yes
    fallNachAbsatzZwei := .yes }

def venueElsewhere : Zustaendigkeit :=
  { venueAtProperty with
    bezeichnung := "Klage bei einem Gericht außerhalb des Grundstücksbezirks"
    grundstueckImBezirkDesGerichts := .no }

theorem venue_at_property_supports_general_and_exclusive_jurisdiction :
    venueAtProperty.generalVenue.established ∧ venueAtProperty.exclusiveVenue.established ∧
    venueElsewhere.generalVenue.established false ∧ venueElsewhere.exclusiveVenue.established false := by decide

def annulment : Beschlussklage :=
  { bezeichnung := "Anfechtung des Beschlusses B 2026-1"
    klaegerIstWohnungseigentuemer := .yes
    beschlussGefasst := .yes
    unterbliebeneNotwendigeBeschlussfassung := .no
    klageGegenGemeinschaftGerichtet := .yes
    urteilErgangen := .yes
    nebeninterventionKostenVerursacht := .no
    nebeninterventionGeboten := .no }

def substitution : Beschlussklage :=
  { annulment with
    bezeichnung := "Klage auf Fassung des unterbliebenen notwendigen Beschlusses"
    beschlussGefasst := .no
    unterbliebeneNotwendigeBeschlussfassung := .yes
    urteilErgangen := .no }

def wrongDefendant : Beschlussklage :=
  { annulment with
    bezeichnung := "Klage gegen einen einzelnen Wohnungseigentümer statt gegen die Gemeinschaft"
    klageGegenGemeinschaftGerichtet := .no
    urteilErgangen := .no }

def interventionRequired : Beschlussklage :=
  { annulment with
    bezeichnung := "Beschlussklage mit gebotener Nebenintervention"
    nebeninterventionKostenVerursacht := .yes
    nebeninterventionGeboten := .yes }

def interventionNotRequired : Beschlussklage :=
  { interventionRequired with
    bezeichnung := "Beschlussklage mit nicht gebotener Nebenintervention"
    nebeninterventionGeboten := .no }

theorem annulment_substitution_and_judgment_effect_cases :
    annulment.anfechtungUndNichtigkeit.established ∧
    annulment.gegenGemeinschaft.established ∧
    annulment.urteilswirkung.established ∧
    substitution.beschlussersetzung.established ∧
    substitution.gegenGemeinschaft.established ∧
    substitution.anfechtungUndNichtigkeit.established false ∧
    wrongDefendant.gegenGemeinschaft.established false := by decide

theorem intervention_costs_require_a_required_intervention :
    interventionRequired.nebeninterventionskosten.established ∧
    interventionNotRequired.nebeninterventionskosten.established false := by decide

def timely : Anfechtungsfrist :=
  { bezeichnung := "Anfechtungsklage gegen Beschluss B 2026-1"
    monateBisErhebung := 1
    monateBisBegruendung := 2
    zpoFristvorschriftenEntsprechend := .yes }

def lateFiling : Anfechtungsfrist :=
  { timely with
    bezeichnung := "Anfechtungsklage, erst im zweiten Monat erhoben"
    monateBisErhebung := 2 }

def lateReasoning : Anfechtungsfrist :=
  { timely with
    bezeichnung := "Anfechtungsklage, erst im dritten Monat begründet"
    monateBisBegruendung := 3 }

theorem filing_within_one_month_and_reasoning_within_two_months :
    timely.fristgerecht.established ∧ timely.zpoGeltung.established ∧
    lateFiling.fristgerecht.established false ∧
    lateReasoning.fristgerecht.established false := by decide

def beforeDeadline : Veraeusserung :=
  { bezeichnung := "Erstmalige Veräußerung der Wohnung W 1 ohne Zustimmung"
    eintragungsJahr := 1994
    eintragungsMonat := 1
    eintragungsTag := 14
    erforderlicheZustimmungFehlt := .yes
    eintragungVorgenommen := .yes
    erstmaligeVeraeusserung := .yes
    entgegenstehendeRechtskraeftigeEntscheidung := .no }

def onDeadline : Veraeusserung :=
  { beforeDeadline with
    bezeichnung := "Erstmalige Veräußerung, eingetragen am 15. Januar 1994"
    eintragungsTag := 15 }

def blockedByDecision : Veraeusserung :=
  { beforeDeadline with
    bezeichnung := "Veräußerung mit entgegenstehender rechtskräftiger Entscheidung"
    entgegenstehendeRechtskraeftigeEntscheidung := .yes }

theorem entry_before_15_january_1994_makes_disposition_effective :
    beforeDeadline.wirksamOhneZustimmung.established ∧
    ({ beforeDeadline with eintragungsJahr := 1993, eintragungsMonat := 12, eintragungsTag := 31 } : Veraeusserung).wirksamOhneZustimmung.established ∧
    onDeadline.wirksamOhneZustimmung.established false ∧
    blockedByDecision.wirksamOhneZustimmung.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String) : PackageCase :=
  ⟨"weg-" ++ id, description, findings, none, [], issues⟩

def cases : List PackageCase := [
  demo "43-venue-at-property" "Das Grundstück liegt im Bezirk des angerufenen Gerichts; es geht um eine Beschlussklage nach § 44."
    venueAtProperty.findings
    ["Der Bezirk des Grundstücks und die Fallgruppe des § 43 Abs. 2 sind festgestellt."],
  demo "43-venue-elsewhere" "Das Grundstück liegt nicht im Bezirk des angerufenen Gerichts."
    venueElsewhere.findings
    ["Der Bezirk des Grundstücks und die Fallgruppe des § 43 Abs. 2 sind festgestellt."],
  demo "44-annulment-and-judgment" "Ein Wohnungseigentümer ficht einen gefassten Beschluss gegen die Gemeinschaft an; ein Urteil ist ergangen."
    annulment.findings
    ["Klägerstellung, Beschlusslage und Urteilsergangen sind festgestellt."],
  demo "44-substitution" "Eine notwendige Beschlussfassung ist unterblieben; der Kläger begehrt die Fassung des Beschlusses."
    substitution.findings
    ["Die unterbliebene notwendige Beschlussfassung ist festgestellt."],
  demo "44-wrong-defendant" "Die Klage richtet sich nicht gegen die Gemeinschaft der Wohnungseigentümer."
    wrongDefendant.findings
    ["Die Klagegegnerstellung ist festgestellt."],
  demo "44-intervention-required" "Die Kosten stammen aus einer gebotenen Nebenintervention."
    interventionRequired.findings
    ["Die Verursachung durch Nebenintervention und ihre Gebotenheit sind festgestellt."],
  demo "44-intervention-not-required" "Die Kosten stammen aus einer Nebenintervention, die nicht geboten war."
    interventionNotRequired.findings
    ["Die Verursachung durch Nebenintervention und ihre Gebotenheit sind festgestellt."],
  demo "45-timely" "Die Anfechtungsklage wird einen Monat nach Beschlussfassung erhoben und zwei Monate danach begründet."
    timely.findings
    ["Nur die Monatsabstände ab Beschlussfassung sind als Nat-Felder festgestellt; die kalendarische Berechnung nach §§ 187–193 BGB und §§ 233–238 ZPO ist Prämisse, nicht ausgeführt."],
  demo "45-late-filing" "Die Anfechtungsklage wird erst zwei Monate nach Beschlussfassung erhoben."
    lateFiling.findings
    ["Nur die Monatsabstände ab Beschlussfassung sind als Nat-Felder festgestellt; die kalendarische Berechnung nach §§ 187–193 BGB und §§ 233–238 ZPO ist Prämisse, nicht ausgeführt."],
  demo "45-late-reasoning" "Die Anfechtungsklage wird einen Monat nach Beschlussfassung erhoben, aber erst drei Monate danach begründet."
    lateReasoning.findings
    ["Nur die Monatsabstände ab Beschlussfassung sind als Nat-Felder festgestellt; die kalendarische Berechnung nach §§ 187–193 BGB und §§ 233–238 ZPO ist Prämisse, nicht ausgeführt."],
  demo "46-before-15-january-1994" "Die erstmalige Veräußerung wird am 14. Januar 1994 eingetragen; die erforderliche Zustimmung fehlt, eine entgegenstehende Entscheidung liegt nicht vor."
    beforeDeadline.findings
    ["Eintragungsart und -datum, erstmalige Veräußerung, fehlende Zustimmung und das Fehlen einer entgegenstehenden rechtskräftigen Entscheidung sind festgestellt; sonstige Voraussetzungen sind nicht geprüft."],
  demo "46-on-15-january-1994" "Die erstmalige Veräußerung wird am 15. Januar 1994 eingetragen; die erforderliche Zustimmung fehlt."
    onDeadline.findings
    ["Eintragungsart und -datum, erstmalige Veräußerung, fehlende Zustimmung und das Fehlen einer entgegenstehenden rechtskräftigen Entscheidung sind festgestellt; sonstige Voraussetzungen sind nicht geprüft."],
  demo "46-opposing-decision" "Die Eintragung erfolgte vor dem 15. Januar 1994, aber eine rechtskräftige gerichtliche Entscheidung steht entgegen."
    blockedByDecision.findings
    ["Eintragungsart und -datum, erstmalige Veräußerung, fehlende Zustimmung und das Fehlen einer entgegenstehenden rechtskräftigen Entscheidung sind festgestellt; sonstige Voraussetzungen sind nicht geprüft."]
]

end Examples

def package : Package :=
  ⟨"beschlussklagen-fristen", "Zuständigkeit, Beschlussklagen und Fristen nach §§ 43–46 WEG", Examples.cases⟩

end GermanLegalLean.WEG.BeschlussklagenFristen
